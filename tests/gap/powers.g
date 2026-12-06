# gap checks for reciprocals, fractions, powers and roots (cyclic product)
#   gap -q powers.g
# a number is [k, a]: sign k (0 = +, 1 = |, 2 = -) and rational size a, [0, 0] is zero.
# the cyclic product is the product in Q(w), w = E(3), through x -> a * w^k.
# so products, reciprocals and roots here are done by gap's own cyclotomics,
# not by the sign rule, and ⊙ is the only thing written out by hand.
die := function(msg) Print("FAIL: ", msg, "\n"); QUIT_GAP(1); end;
SizeScreen([200, 24]);
ok := function(msg) Print("  ok   ", msg, "\n"); end;
w := E(3); Z0 := [0, 0]; U1 := [0, 1];
mk := function(k, a) if a = 0 then return Z0; fi; return [k mod 3, a]; end;
emb := function(x) return x[2] * w^x[1]; end;
# back from Q(w): the number must be a * w^k with a > 0 rational
unemb := function(z)
  local k, q;
  if z = 0 then return Z0; fi;
  for k in [0..2] do
    q := z / w^k;
    if IsRat(q) and q > 0 then return [k, q]; fi;
  od;
  return fail;   # not on any ray
end;
mul := function(x, y) return unemb(emb(x) * emb(y)); end;
recip := function(x) return unemb(Inverse(emb(x))); end;
dv := function(x, y) return unemb(emb(x) / emb(y)); end;
comb := function(x, y)
  if x[2] = 0 then return y; fi;
  if y[2] = 0 then return x; fi;
  if x[1] = y[1] then return [x[1], x[2] + y[2]]; fi;
  if x[2] > y[2] then return mk(x[1], x[2] - y[2]); fi;
  if y[2] > x[2] then return mk(y[1], y[2] - x[2]); fi;
  return Z0;
end;
rs := RandomSource(IsMersenneTwister, 11);
rn := function(nz)
  local a;
  repeat a := Random(rs, [0..30]) / Random(rs, [1..30]); until a <> 0 or not nz;
  return mk(Random(rs, [0..2]), a);
end;

# ------------------------------------------------------------ reciprocals
if recip([1, 2]) <> [2, 1/2] or recip([2, 2]) <> [1, 1/2] then die("1/|2"); fi;
grid := Set(Concatenation(List([0..2], k -> List(Cartesian([1..6], [1..6]), pq -> mk(k, pq[1] / pq[2])))));
for x in grid do
  if Filtered(grid, y -> mul(x, y) = U1) <> Filtered([recip(x)], y -> y in grid) then die("recip unique"); fi;
  if recip(x) <> [(-x[1]) mod 3, 1 / x[2]] then die("recip formula"); fi;
od;
ok("1/x is the field inverse, it's (inverse sign, 1/size), and it's the only y with xy = +1");

# ------------------------------------------------------------ distributivity and fractions
for i in [1..20000] do
  x := rn(false); y := rn(false); z := rn(false);
  if mul(x, comb(y, z)) <> comb(mul(x, y), mul(x, z)) then die("distrib"); fi;
od;
ok("x(y ⊙ z) = xy ⊙ xz on 20 000 random triples");
eqs := 0;
for i in [1..30000] do
  a := rn(false); b := rn(true); c := rn(false); d := rn(true);
  if comb(dv(a, b), dv(c, d)) <> dv(comb(mul(a, d), mul(b, c)), mul(b, d)) then die("frac add"); fi;
od;
small := Concatenation([Z0], List(Cartesian([0..2], [1..5]), p -> [p[1], p[2]]));
nz := Filtered(small, x -> x <> Z0);
for a in small do for b in nz do for c in small do for d in nz do
  e := dv(a, b) = dv(c, d);
  if e then eqs := eqs + 1; fi;
  if e <> (mul(a, d) = mul(b, c)) then die("frac eq"); fi;
od; od; od; od;
ok(Concatenation("a/b ⊙ c/d = (ad ⊙ bc)/(bd) on 30 000 random fractions; a/b = c/d iff ad = bc (",
   String(eqs), " equal pairs)"));
if dv([1, 3], [2, 2]) <> [2, 3/2] then die("|3 / -2"); fi;
ok("|3 / −2 = −3/2");

# ------------------------------------------------------------ powers
for x in grid do for n in [0..9] do
  if unemb(emb(x)^n) <> mk(x[1] * n, x[2]^n) then die("pow"); fi;
od; od;
ok("(s·a)^n = s^n · a^n, the sign going round every 3 steps");

# ------------------------------------------------------------ roots, from gap's factoring over Q(w)
x := Indeterminate(CF(3), "x");
onray := r -> unemb(r) <> fail;
for n in [1..9] do for k in [0..2] do for b in [1, 2, 3, 1/2, 2/3] do
  y := mk(k, b^n);
  roots := Filtered(RootsOfUPol(CF(3), x^n - emb(y)), onray);
  if n mod 3 <> 0 then want := 1; elif k = 0 then want := 3; else want := 0; fi;
  if Length(roots) <> want then die(Concatenation("roots ", String([n, k, b]))); fi;
od; od; od;
ok("x^n = y over Q(w): 1 root on the rays if 3 ∤ n; if 3 | n, 3 for positive y, 0 otherwise");
if List(Filtered(RootsOfUPol(CF(3), x^2 - emb([2, 4])), onray), unemb) <> [[1, 2]] then die("sqrt(-4)"); fi;
ok("√(−4) = |2 only");
# the other square root of −4 in Q(w) is −2w, which sits on no ray
r := RootsOfUPol(CF(3), x^2 - emb([2, 4]));
if Length(r) <> 2 or Number(r, onray) <> 1 then die("other root"); fi;
ok("x² = −4 has two roots in Q(w); exactly one is on a ray");

# ------------------------------------------------------------ rational exponents
for k in [0..2] do if (3 * k) mod 3 <> 0 then die("cube"); fi; od;
for k in [0..2] do for p in [0..11] do for q in Filtered([1..11], q -> q mod 3 <> 0) do
  if (k * p * q * q) mod 3 <> (k * p) mod 3 then die("rational sign"); fi;
od; od; od;
ok("every cube is positive (so no |^(1/3)), and s^(p/q) has sign s^(pq) when 3 ∤ q");
QUIT_GAP(0);
