/*
 * plec.h  --  pleccative integers in 8, 16, 32, 64 and 128 bits
 *
 * The "thirds" encoding. For an n-bit word (n even), M = (2^n - 1) / 3 = 0x55...55
 * and the codes split into zero plus three equal blocks:
 *
 *     0              ->  0
 *     1    .. M      ->  +1 .. +M        (8-bit: 0x01..0x55)
 *     M+1  .. 2M     ->  |1 .. |M        (8-bit: 0x56..0xaa)
 *     2M+1 .. 3M     ->  -1 .. -M        (8-bit: 0xab..0xff)
 *
 * Every bit pattern is a valid number, there's exactly one zero, and all three rays
 * get the same range. Block order + | - is the cyclic sign order, so multiplying
 * by |1 is just "add M to the code, wrap around".
 *
 * The algorithms here are the ones proved correct in tests/lean/pleccative/bits.lean
 * (Code.add_spec, Code.rot_spec, Code.mulc_spec, div_mod), and test.c checks them
 * exhaustively at 8 bits against a dumb reference.
 *
 * Nothing here ever has undefined behaviour or returns garbage:
 *   - results that don't fit saturate to the biggest size on the right ray and set
 *     PLEC_OVERFLOW in *st (st may be NULL if you don't care)
 *   - division by zero returns 0 and sets PLEC_DIV_ZERO
 *   - subtraction returns 1 or 2 answers (|1 - |2 really is +1 or -1)
 *
 * Header only. C99 + the GCC/Clang unsigned __int128 extension for the 128-bit type.
 */
#ifndef plec_h
#define plec_h

#include <stdint.h>
#include <stddef.h>

typedef enum { plec_ok = 0, plec_overflow = 1, plec_div_zero = 2 } plec_status;

/* rays, numbered so that the sign product is addition mod 3 */
enum { plec_ray_pos = 0, plec_ray_plec = 1, plec_ray_neg = 2 };

typedef unsigned __int128 plec_u128;

static inline void plec_flag(plec_status *st, plec_status f) {
    if (st) *st = (plec_status)(*st | f);
}

#define plec_define(bits, ty)                                                              \
typedef ty plec##bits;                                                                     \
                                                                                       \
/* largest size on each ray: 0x55...55 */                                              \
static inline ty plec##bits##_max(void) { return (ty)(((ty)~(ty)0) / 3); }                    \
                                                                                       \
/* which ray a code is on (0 counts as +) */                                           \
static inline int plec##bits##_ray(ty c) {                                                 \
    const ty cap = plec##bits##_max();                                                       \
    return (c > cap) + (c > 2 * cap);                                                      \
}                                                                                      \
                                                                                       \
static inline ty plec##bits##_size(ty c) {                                                  \
    const ty cap = plec##bits##_max();                                                       \
    return (ty)(c - (ty)plec##bits##_ray(c) * cap);                                           \
}                                                                                      \
                                                                                       \
/* build a code from ray + size, saturating */                                         \
static inline ty plec##bits##_make(int ray, ty size, plec_status *st) {                     \
    const ty cap = plec##bits##_max();                                                       \
    if (size == 0) return 0;                                                           \
    if (size > cap) { size = cap; plec_flag(st, plec_overflow); }                          \
    return (ty)((ty)ray * cap + size);                                                     \
}                                                                                      \
                                                                                       \
/* x + y, the Arms addition. Same ray: add the size onto the code.               */    \
/* Different rays: the bigger one loses the smaller size, straight off its code. */    \
/* No branches: zero needs no special case (it's size 0 on the + ray), and the   */    \
/* selects compile to conditional moves. Lean: Code.add_spec, Code.addBL_eq.     */    \
static inline ty plec##bits##_add(ty x, ty y, plec_status *st) {                             \
    const ty cap = plec##bits##_max();                                                       \
    int rx = plec##bits##_ray(x), ry = plec##bits##_ray(y);                                  \
    ty sx = (ty)(x - (ty)rx * cap), sy = (ty)(y - (ty)ry * cap);                                \
    int ovf = sy > (ty)(cap - sx);                                                        \
    ty om = (ty)(0 - (ty)ovf), sm = (ty)(0 - (ty)(rx == ry));       /* all-ones masks */    \
    ty ge = (ty)(0 - (ty)(sx >= sy)), ne = (ty)(0 - (ty)(sx != sy));                        \
    ty same = (ty)(((ty)((ty)rx * cap + cap) & om) | ((ty)(x + sy) & (ty)~om));                  \
    ty big = (ty)((x & ge) | (y & (ty)~ge)), small = (ty)((sy & ge) | (sx & (ty)~ge));      \
    ty diff = (ty)((ty)(big - small) & ne);                                               \
    if (st && (rx == ry) && ovf) *st = (plec_status)(*st | plec_overflow);             \
    return (ty)((same & sm) | (diff & (ty)~sm));                                                     \
}                                                                                      \
                                                                                       \
/* multiply by |1: rotate + -> | -> - -> + */                                          \
static inline ty plec##bits##_rot(ty c) {                                                   \
    const ty cap = plec##bits##_max();                                                       \
    if (c == 0) return 0;                                                              \
    return c <= 2 * cap ? (ty)(c + cap) : (ty)(c - 2 * cap);                                   \
}                                                                                      \
                                                                                       \
/* swap + and -, leave | alone (a symmetry of +, not of the cyclic product) */         \
static inline ty plec##bits##_swap(ty c) {                                                  \
    const ty cap = plec##bits##_max();                                                       \
    if (c == 0) return c;                                                              \
    if (c <= cap) return (ty)(c + 2 * cap);                                                 \
    if (c > 2 * cap) return (ty)(c - 2 * cap);                                              \
    return c;                                                                          \
}                                                                                      \
                                                                                       \
/* cyclic product: rays add mod 3, sizes multiply */                                   \
static inline ty plec##bits##_mul(ty x, ty y, plec_status *st) {                             \
    if (x == 0 || y == 0) return 0;                                                    \
    int r = (plec##bits##_ray(x) + plec##bits##_ray(y)) % 3;                                 \
    ty p;                                                                               \
    if (__builtin_mul_overflow(plec##bits##_size(x), plec##bits##_size(y), &p)) {             \
        plec_flag(st, plec_overflow); p = plec##bits##_max();                             \
    }                                                                                  \
    return plec##bits##_make(r, p, st);                                                   \
}                                                                                      \
                                                                                       \
/* x = q*y + r, r on x's ray, size(r) < size(y) */                                     \
static inline void plec##bits##_divmod(ty x, ty y, ty *q, ty *r, plec_status *st) {           \
    if (y == 0) { plec_flag(st, plec_div_zero); *q = 0; *r = 0; return; }              \
    int rx = plec##bits##_ray(x), ry = plec##bits##_ray(y);                                  \
    ty sx = plec##bits##_size(x), sy = plec##bits##_size(y);                                  \
    *q = plec##bits##_make((rx - ry + 3) % 3, (ty)(sx / sy), st);                          \
    *r = plec##bits##_make(rx, (ty)(sx % sy), st);                                         \
}                                                                                      \
                                                                                       \
/* x^k */                                                                              \
static inline ty plec##bits##_pow(ty x, unsigned k, plec_status *st) {                      \
    ty acc = plec##bits##_make(plec_ray_pos, 1, st);                                           \
    while (k--) acc = plec##bits##_mul(acc, x, st);                                       \
    return acc;                                                                        \
}                                                                                      \
                                                                                       \
/* x - y as a set: "what do I add to y to get x". 1 or 2 answers. */                   \
typedef struct { ty a, b; int n; } plec##bits##_set;                                       \
static inline plec##bits##_set plec##bits##_sub(ty x, ty y, plec_status *st) {                 \
    plec##bits##_set out = {0, 0, 1};                                                     \
    if (y == 0) { out.a = x; return out; }                                             \
    int rx = plec##bits##_ray(x), ry = plec##bits##_ray(y);                                  \
    ty sx = plec##bits##_size(x), sy = plec##bits##_size(y);                                  \
    if (x != 0 && rx != ry) {              /* crossing rays: +3 - |2 = +5 */            \
        out.a = plec##bits##_make(rx, (ty)(sx + sy), st);  /* 2M < 2^n, can't wrap */      \
        return out;                                                                    \
    }                                                                                  \
    if (x != 0 && sx >= sy) { out.a = plec##bits##_make(ry, (ty)(sx - sy), st); return out; } \
    /* undershoot (or x = 0): one answer on each of the other two rays */              \
    ty d = (ty)(sy - (x == 0 ? 0 : sx));                                                 \
    out.a = plec##bits##_make((ry + 1) % 3, d, st);                                       \
    out.b = plec##bits##_make((ry + 2) % 3, d, st);                                       \
    out.n = 2;                                                                         \
    return out;                                                                        \
}

plec_define(8, uint8_t)
plec_define(16, uint16_t)
plec_define(32, uint32_t)
plec_define(64, uint64_t)
plec_define(128, plec_u128)

/*
 * Hyperaddition accumulator. Adding is one indexed integer add, so it's associative,
 * order-free and vectorizes. When you're done you can ask for Balance (the single
 * fair answer) or whether a given number is in the hypersum (the ball).
 * Totals are 128-bit, so you can add 2^64 64-bit numbers before it can overflow.
 */
typedef struct { plec_u128 t[3]; int overflow; } plec_acc;

static inline void plec_acc_init(plec_acc *a) { a->t[0] = a->t[1] = a->t[2] = 0; a->overflow = 0; }

#define plec_acc_define(bits)                                                             \
static inline void plec_acc_add##bits(plec_acc *a, plec##bits x) {                           \
    plec_u128 s = plec##bits##_size(x), old = a->t[plec##bits##_ray(x)];                     \
    a->t[plec##bits##_ray(x)] = old + s;                                                  \
    if (old + s < old) a->overflow = 1;                                                \
}
plec_acc_define(8)
plec_acc_define(16)
plec_acc_define(32)
plec_acc_define(64)
plec_acc_define(128)

/* rank the rays: biggest total first */
static inline void plec_acc_rank(const plec_acc *a, int *l, int *m, int *s) {
    int i0 = 0, i1 = 1, i2 = 2, tmp;
    if (a->t[i1] > a->t[i0]) { tmp = i0; i0 = i1; i1 = tmp; }
    if (a->t[i2] > a->t[i1]) { tmp = i1; i1 = i2; i2 = tmp; }
    if (a->t[i1] > a->t[i0]) { tmp = i0; i0 = i1; i1 = tmp; }
    *l = i0; *m = i1; *s = i2;
}

/* Balance: knock the smallest total off all three, then add what's left */
static inline void plec_acc_balance(const plec_acc *a, int *ray, plec_u128 *size) {
    int l, m, s;
    plec_acc_rank(a, &l, &m, &s);
    *ray = l;
    *size = a->t[l] - a->t[m];
}

/* radius of the hypersum ball = smallest total */
static inline plec_u128 plec_acc_radius(const plec_acc *a) {
    int l, m, s;
    plec_acc_rank(a, &l, &m, &s);
    return a->t[s];
}

/* is (ray, size) in the hypersum? The triangle test (integer version, so parity too). */
static inline int plec_acc_contains(const plec_acc *a, int ray, plec_u128 size) {
    plec_u128 p[3] = {a->t[0], a->t[1], a->t[2]};
    if (size) {
        if (size > p[ray]) return 0;
        p[ray] -= size;
    }
    if (p[0] > p[1] + p[2] || p[1] > p[0] + p[2] || p[2] > p[0] + p[1]) return 0;
    return ((p[0] + p[1] + p[2]) & 1) == 0;
}

#endif /* PLEC_H */
