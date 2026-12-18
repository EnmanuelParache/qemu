/*
 * I3C controller on a socket.
 *
 * Plays the external I3C controller of a DesignWare I3C core that runs in the
 * target role: a program that connects to the socket drives private
 * transfers and CCCs, and receives the target's replies and IBIs. The frames
 * are the ones of the Caliptra MCU emulator's I3C socket.
 *
 * Client to device:  to_addr (1 byte), command (8 bytes, little endian), then
 *                    the data of a write.
 * Device to client:  ibi (1 byte, the MDB of an IBI or 0), from_addr (1 byte),
 *                    response descriptor (4 bytes, little endian), then the
 *                    data of a read or of an IBI.
 *
 * The command is a TCRI regular command (attribute 0) for a private transfer
 * and an immediate command (attribute 1) for a CCC:
 *   regular:   tid [6:3], rnw [29], toc [31], data length [63:48]
 *   immediate: tid [6:3], cmd [14:7] with cp [15] set for a CCC, dtt [25:23]
 *              data bytes in [39:32] ... [63:56], rnw [29], toc [31]
 * The response descriptor holds the data length in [15:0], the tid in [27:24]
 * and the error in [31:28]: 0 for success, 5 when the address was NACKed.
 *
 * ENTDAA is the immediate command with cmd = 0x07: the first data byte is
 * the dynamic address to assign, and the response holds PID, BCR and DCR.
 *
 * Like the Caliptra socket, the device does not answer a private write unless
 * `write-response` is set. With `assign-address`, the device runs ENTDAA by
 * itself to give the target that dynamic address.
 *
 * A read the target NACKs because it has nothing staged yet is retried for
 * `read-retry-ms` before the device answers with the NACK error.
 *
 * SPDX-License-Identifier: GPL-2.0-or-later
 */

#include "qemu/osdep.h"
#include "qemu/log.h"
#include "qemu/timer.h"
#include "qemu/module.h"
#include "qemu/bswap.h"
#include "qemu/bitops.h"
#include "qapi/error.h"
#include "chardev/char-fe.h"
#include "hw/core/qdev-properties.h"
#include "hw/core/qdev-properties-system.h"
#include "hw/i3c/i3c.h"
#include "hw/i3c/dw-i3c.h"

#define TYPE_I3C_SOCKET "i3c-socket"
OBJECT_DECLARE_SIMPLE_TYPE(I3CSocket, I3C_SOCKET)

#define TYPE_I3C_SOCKET_BUS "i3c-socket-bus"

#define HDR_LEN 9
#define MAX_DATA 4096
#define RESP_ERR_NACK 5
#define RESP_ERR_ABORT 8

typedef struct SockCmd {
    uint8_t addr;
    uint64_t raw;
    uint8_t *data;
    uint32_t data_len;
} SockCmd;

struct I3CSocket {
    DeviceState parent_obj;

    CharFrontend chr;
    DWI3C *target;
    I3CBus *bus;
    uint32_t read_retry_ms;
    /* The Caliptra socket does not answer a private write. */
    bool write_response;
    /* Dynamic address to assign to the target, 0 for none. */
    uint8_t assign_address;
    QEMUTimer *daa_timer;

    uint8_t rx[HDR_LEN + MAX_DATA];
    uint32_t rx_len;

    /* A read waiting for the target to stage its data. */
    bool pending;
    SockCmd cmd;
    int64_t deadline_ms;
    QEMUTimer *retry_timer;

    /* The IBI being received from the target. */
    uint8_t ibi_addr;
    uint8_t ibi_buf[MAX_DATA];
    uint32_t ibi_len;
};

static void i3c_socket_reply(I3CSocket *s, uint8_t ibi, uint8_t from,
                             uint8_t tid, uint8_t err, const uint8_t *data,
                             uint32_t len)
{
    uint8_t hdr[6];
    uint32_t desc = (len & 0xffff) | ((tid & 0xf) << 24) | ((err & 0xf) << 28);

    hdr[0] = ibi;
    hdr[1] = from;
    stl_le_p(hdr + 2, desc);
    qemu_chr_fe_write_all(&s->chr, hdr, sizeof(hdr));
    if (len) {
        qemu_chr_fe_write_all(&s->chr, data, len);
    }
}

/* Runs the command. Returns false if a read should be retried. */
static bool i3c_socket_exec(I3CSocket *s, SockCmd *c, bool final_try)
{
    I3CBus *bus = s->bus;
    uint8_t tid = extract64(c->raw, 3, 4);
    bool rnw = extract64(c->raw, 29, 1);
    bool toc = extract64(c->raw, 31, 1);
    uint8_t attr = extract64(c->raw, 0, 3);
    uint8_t out[MAX_DATA];
    uint32_t num = 0;
    uint8_t err = 0;
    int ret;

    if (attr == 1) {
        /* Immediate: a CCC. */
        uint8_t ccc = extract64(c->raw, 7, 8);
        uint8_t dtt = extract64(c->raw, 23, 3);
        uint8_t imm[4];

        for (int i = 0; i < 4; i++) {
            imm[i] = extract64(c->raw, 32 + 8 * i, 8);
        }

        if (ccc == I3C_CCC_ENTDAA) {
            uint8_t info[I3C_ENTDAA_SIZE];
            uint32_t got = 0;

            ret = i3c_start_send(bus, I3C_BROADCAST);
            ret = ret ? ret : i3c_send_byte(bus, ccc);
            ret = ret ? ret : i3c_start_send(bus, I3C_BROADCAST);
            ret = ret ? ret : i3c_recv(bus, info, sizeof(info), &got);
            if (!ret) {
                ret = i3c_send_byte(bus, imm[0]);
                memcpy(out, info, sizeof(info));
                num = sizeof(info);
            }
            i3c_end_transfer(bus);
            err = ret ? RESP_ERR_NACK : 0;
        } else if (ccc < 0x80) {
            ret = i3c_start_send(bus, I3C_BROADCAST);
            ret = ret ? ret : i3c_send_byte(bus, ccc);
            for (int i = 0; !ret && i < dtt; i++) {
                ret = i3c_send_byte(bus, imm[i]);
            }
            i3c_end_transfer(bus);
            err = ret ? RESP_ERR_NACK : 0;
        } else {
            uint32_t sent;

            ret = i3c_start_send(bus, I3C_BROADCAST);
            ret = ret ? ret : i3c_send_byte(bus, ccc);
            if (!ret) {
                ret = rnw ? i3c_start_recv(bus, c->addr) :
                            i3c_start_send(bus, c->addr);
            }
            if (!ret && rnw) {
                ret = i3c_recv(bus, out, MAX(dtt, 1), &num);
            } else if (!ret && dtt) {
                ret = i3c_send(bus, imm, dtt, &sent);
            }
            i3c_end_transfer(bus);
            err = ret ? RESP_ERR_NACK : 0;
        }
        i3c_socket_reply(s, 0, c->addr, tid, err, out, num);
        return true;
    }

    if (rnw) {
        /* A length of 0 reads what the target offers, as the tool does. */
        uint32_t want = MIN(extract64(c->raw, 48, 16), MAX_DATA);

        if (want == 0) {
            want = MAX_DATA;
        }

        ret = i3c_start_recv(bus, c->addr);
        if (ret) {
            if (!final_try) {
                return false;
            }
            i3c_socket_reply(s, 0, c->addr, tid, RESP_ERR_NACK, NULL, 0);
            return true;
        }
        uint8_t *buf = g_malloc(MAX_DATA);

        ret = i3c_recv(bus, buf, want, &num);
        if (toc) {
            i3c_end_transfer(bus);
        }
        i3c_socket_reply(s, 0, c->addr, tid, ret ? RESP_ERR_ABORT : 0, buf,
                         ret ? 0 : num);
        g_free(buf);
        return true;
    }

    /* Private write. */
    ret = i3c_start_send(bus, c->addr);
    if (!ret) {
        ret = i3c_send(bus, c->data, c->data_len, &num);
    }
    if (toc || ret) {
        i3c_end_transfer(bus);
    }
    /* The length of a write response is the number of bytes left unsent. */
    if (s->write_response || ret) {
        i3c_socket_reply(s, 0, c->addr, tid, ret ? RESP_ERR_NACK : 0, NULL, 0);
    }
    return true;
}

static void i3c_socket_consume(I3CSocket *s);

/*
 * Assigns `assign-address` to the target as soon as the target answers, and
 * again after a reset has taken the address away.
 */
static void i3c_socket_daa_tick(void *opaque)
{
    I3CSocket *s = opaque;
    I3CTarget *t = I3C_TARGET(&s->target->tgt);

    if (s->target->tgt_attached && !t->address && !s->pending) {
        uint8_t info[I3C_ENTDAA_SIZE];
        uint32_t got = 0;
        int ret;

        ret = i3c_start_send(s->bus, I3C_BROADCAST);
        ret = ret ? ret : i3c_send_byte(s->bus, I3C_CCC_ENTDAA);
        ret = ret ? ret : i3c_start_send(s->bus, I3C_BROADCAST);
        ret = ret ? ret : i3c_recv(s->bus, info, sizeof(info), &got);
        if (!ret) {
            i3c_send_byte(s->bus, s->assign_address);
        }
        i3c_end_transfer(s->bus);
    }
    timer_mod(s->daa_timer, qemu_clock_get_ms(QEMU_CLOCK_REALTIME) + 50);
}

static void i3c_socket_retry(void *opaque)
{
    I3CSocket *s = opaque;
    int64_t now = qemu_clock_get_ms(QEMU_CLOCK_REALTIME);
    bool final_try = now >= s->deadline_ms;

    if (!s->pending) {
        return;
    }
    if (i3c_socket_exec(s, &s->cmd, final_try)) {
        s->pending = false;
        g_free(s->cmd.data);
        s->cmd.data = NULL;
        i3c_socket_consume(s);
    } else {
        timer_mod(s->retry_timer, now + 1);
    }
}

static void i3c_socket_run(I3CSocket *s, SockCmd *c)
{
    if (i3c_socket_exec(s, c, s->read_retry_ms == 0)) {
        g_free(c->data);
        c->data = NULL;
        return;
    }
    s->pending = true;
    s->cmd = *c;
    c->data = NULL;
    s->deadline_ms = qemu_clock_get_ms(QEMU_CLOCK_REALTIME) + s->read_retry_ms;
    timer_mod(s->retry_timer, qemu_clock_get_ms(QEMU_CLOCK_REALTIME) + 1);
}

/* Takes as many whole frames as the receive buffer holds. */
static void i3c_socket_consume(I3CSocket *s)
{
    while (!s->pending && s->rx_len >= HDR_LEN) {
        uint64_t raw = ldq_le_p(s->rx + 1);
        bool rnw = extract64(raw, 29, 1);
        uint8_t attr = extract64(raw, 0, 3);
        uint32_t data_len = (attr == 0 && !rnw) ? extract64(raw, 48, 16) : 0;
        SockCmd c;

        if (data_len > MAX_DATA) {
            qemu_log_mask(LOG_GUEST_ERROR, "i3c-socket: frame too long\n");
            s->rx_len = 0;
            return;
        }
        if (s->rx_len < HDR_LEN + data_len) {
            return;
        }
        c.addr = s->rx[0];
        c.raw = raw;
        c.data_len = data_len;
        c.data = g_memdup2(s->rx + HDR_LEN, data_len ? data_len : 1);
        memmove(s->rx, s->rx + HDR_LEN + data_len,
                s->rx_len - HDR_LEN - data_len);
        s->rx_len -= HDR_LEN + data_len;
        i3c_socket_run(s, &c);
    }
}

static int i3c_socket_can_read(void *opaque)
{
    I3CSocket *s = opaque;

    return sizeof(s->rx) - s->rx_len;
}

static void i3c_socket_read(void *opaque, const uint8_t *buf, int size)
{
    I3CSocket *s = opaque;

    memcpy(s->rx + s->rx_len, buf, size);
    s->rx_len += size;
    i3c_socket_consume(s);
}

static int i3c_socket_ibi_handle(I3CBus *bus, uint8_t addr, bool is_recv)
{
    I3CSocket *s = I3C_SOCKET(bus->parent_obj.parent);

    s->ibi_addr = addr;
    s->ibi_len = 0;
    /* A hot-join request is the one IBI that is not a target interrupt. */
    return 0;
}

static int i3c_socket_ibi_recv(I3CBus *bus, uint8_t data)
{
    I3CSocket *s = I3C_SOCKET(bus->parent_obj.parent);

    if (s->ibi_len >= sizeof(s->ibi_buf)) {
        return -1;
    }
    s->ibi_buf[s->ibi_len++] = data;
    return 0;
}

static int i3c_socket_ibi_finish(I3CBus *bus)
{
    I3CSocket *s = I3C_SOCKET(bus->parent_obj.parent);

    if (s->ibi_addr != I3C_HJ_ADDR && s->ibi_len) {
        /* The first byte is the MDB, the rest is the payload. */
        i3c_socket_reply(s, s->ibi_buf[0], s->ibi_addr, 0, 0,
                         s->ibi_buf + 1, s->ibi_len - 1);
    }
    s->ibi_len = 0;
    return 0;
}

static void i3c_socket_realize(DeviceState *dev, Error **errp)
{
    I3CSocket *s = I3C_SOCKET(dev);

    if (!s->target) {
        error_setg(errp, "i3c-socket needs the 'target' link");
        return;
    }
    if (!qemu_chr_fe_backend_connected(&s->chr)) {
        error_setg(errp, "i3c-socket needs a chardev");
        return;
    }
    s->bus = i3c_init_bus_type(TYPE_I3C_SOCKET_BUS, dev, "i3c-socket");
    if (!dw_i3c_attach_target_bus(s->target, s->bus, errp)) {
        return;
    }
    s->retry_timer = timer_new_ms(QEMU_CLOCK_REALTIME, i3c_socket_retry, s);
    qemu_chr_fe_set_handlers(&s->chr, i3c_socket_can_read, i3c_socket_read,
                             NULL, NULL, s, NULL, true);
    if (s->assign_address) {
        s->daa_timer = timer_new_ms(QEMU_CLOCK_REALTIME, i3c_socket_daa_tick,
                                    s);
        timer_mod(s->daa_timer, qemu_clock_get_ms(QEMU_CLOCK_REALTIME) + 50);
    }
}

static const Property i3c_socket_props[] = {
    DEFINE_PROP_CHR("chardev", I3CSocket, chr),
    DEFINE_PROP_LINK("target", I3CSocket, target, TYPE_DW_I3C, DWI3C *),
    DEFINE_PROP_UINT32("read-retry-ms", I3CSocket, read_retry_ms, 200),
    DEFINE_PROP_BOOL("write-response", I3CSocket, write_response, false),
    DEFINE_PROP_UINT8("assign-address", I3CSocket, assign_address, 0),
};

static void i3c_socket_class_init(ObjectClass *klass, const void *data)
{
    DeviceClass *dc = DEVICE_CLASS(klass);

    dc->realize = i3c_socket_realize;
    dc->desc = "I3C controller on a socket";
    device_class_set_props(dc, i3c_socket_props);
    set_bit(DEVICE_CATEGORY_MISC, dc->categories);
}

static void i3c_socket_bus_class_init(ObjectClass *klass, const void *data)
{
    I3CBusClass *bc = I3C_BUS_CLASS(klass);

    bc->ibi_handle = i3c_socket_ibi_handle;
    bc->ibi_recv = i3c_socket_ibi_recv;
    bc->ibi_finish = i3c_socket_ibi_finish;
}

static const TypeInfo i3c_socket_types[] = {
    {
        .name = TYPE_I3C_SOCKET,
        .parent = TYPE_DEVICE,
        .instance_size = sizeof(I3CSocket),
        .class_init = i3c_socket_class_init,
    },
    {
        .name = TYPE_I3C_SOCKET_BUS,
        .parent = TYPE_I3C_BUS,
        .class_init = i3c_socket_bus_class_init,
    },
};

DEFINE_TYPES(i3c_socket_types)
