/* tiny exported wrappers so scripts/check_c_vs_python.py can call plec.h via ctypes */
#include "plec.h"
#define shim(bits, ty) \
ty shim_add##bits(ty x, ty y) { return plec##bits##_add(x, y, NULL); } \
ty shim_mul##bits(ty x, ty y) { return plec##bits##_mul(x, y, NULL); } \
ty shim_rot##bits(ty x) { return plec##bits##_rot(x); } \
int shim_sub##bits(ty x, ty y, ty *a, ty *b) { plec##bits##_set s = plec##bits##_sub(x, y, NULL); *a = s.a; *b = s.b; return s.n; }
shim(8, uint8_t)
shim(16, uint16_t)
shim(32, uint32_t)
shim(64, uint64_t)
