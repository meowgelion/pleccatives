# gap cross-checks for the mathlib add-on (real sizes, the pleccative hyperfield)
#   gap -q real_addons.g
# signs: 1 = +, 2 = -, 3 = |  ; a number is [sign, size] with rational size, [1, 0] is zero
die := function(msg) Print("FAIL: ", msg, "\n"); QUIT_GAP(1); end;
SizeScreen([200, 24]);
ok := function(msg) Print("  ok   ", msg, "\n"); end;
S := [1..3]; Z0 := [1, 0];
mk := function(s, r) if r = 0 then return Z0; fi; return [s, r]; end;
comb := function(x, y)
  if x[2] = 0 then return y; fi;
  if y[2] = 0 then return x; fi;
  if x[1] = y[1] then return [x[1], x[2] + y[2]]; fi;
  if x[2] > y[2] then return mk(x[1], x[2] - y[2]); fi;
  if y[2] > x[2] then return mk(y[1], y[2] - x[2]); fi;
  return Z0;
end;
rs := RandomSource(IsMersenneTwister, 2026);
rq := function() return Random(rs, [0..36]) / Random(rs, [1..12]); end;
rn := function() return mk(Random(rs, S), rq()); end;

# ---------------------------------------------------------------- associator, rational sizes
pred := function(x, y, z)
  return not (Size(Set([x[1], y[1], z[1]])) = 3 and x[2] > 0 and y[2] > 0 and z[2] > 0
              and y[2] < x[2] + z[2]);
end;
for i in [1..50000] do
  x := rn(); y := rn(); z := rn();
  if (comb(comb(x, y), z) = comb(x, comb(y, z))) <> pred(x, y, z) then die("assoc"); fi;
od;
ok("associator theorem on 50 000 random rational triples");

# ---------------------------------------------------------------- hypersum ball, rational sizes
inhyper := function(p, x)
  local r, P, N, Q;
  r := [0, 0, 0]; if x[2] > 0 then r[x[1]] := x[2]; fi;
  P := p[1] - r[1]; N := p[2] - r[2]; Q := p[3] - r[3];
  return P + N - Q >= 0 and P + Q - N >= 0 and N + Q - P >= 0;
end;
bal := function(p) local m; m := Minimum(p);
  return comb(comb(mk(1, p[1] - m), mk(2, p[2] - m)), mk(3, p[3] - m)); end;
td := function(x, y)
  if x[2] = 0 or y[2] = 0 or x[1] = y[1] then return AbsoluteValue(x[2] - y[2]); fi;
  return x[2] + y[2];
end;
for i in [1..20000] do
  p := [rq(), rq(), rq()]; x := rn();
  if inhyper(p, x) <> (td(x, bal(p)) <= Minimum(p)) then die("ball"); fi;
  if not inhyper(p, bal(p)) then die("balance"); fi;
od;
ok("ball theorem and 'Balance is always reachable' on 20 000 random rational piles");

# ---------------------------------------------------------------- K on a grid
third := function(s, t) return Difference(S, [s, t])[1]; end;
kplus := function(x, y, cand)
  if x[2] > y[2] then return [x]; fi;
  if y[2] > x[2] then return [y]; fi;
  if x[2] = 0 then return [Z0]; fi;
  if x[1] <> y[1] then return [[third(x[1], y[1]), x[2]]]; fi;
  return Filtered(cand, c -> c[2] < x[2]);
end;
f4 := function(p, q)   # 0 is "nothing"
  if p = 0 then return q; fi; if q = 0 then return p; fi;
  if p = q then return 0; fi; return third(p, q);
end;
k3 := function(x, y, z, cand)
  local m, sg, w;
  m := Maximum(x[2], y[2], z[2]); sg := 0;
  for w in [x, y, z] do if m > 0 and w[2] = m then sg := f4(sg, w[1]); fi; od;
  if sg = 0 then return Filtered(cand, c -> c[2] < m or c = Z0); fi;
  return [[sg, m]];
end;
G := Set(List(Cartesian(S, [0..4]), c -> mk(c[1], c[2])));
for x in G do for y in G do for z in G do
  L := Set(Concatenation(List(kplus(x, y, G), v -> kplus(v, z, G))));
  R := Set(Concatenation(List(kplus(y, z, G), v -> kplus(x, v, G))));
  if L <> R or L <> Set(k3(x, y, z, G)) then die("K assoc"); fi;
od; od; od;
ok(Concatenation("K: both bracketings = the three-term sum, all ", String(Size(G)^3), " triples with sizes 0..4"));
if not ForAll(Cartesian(G, G), t -> (Z0 in kplus(t[1], t[2], G)) = (t[1] = t[2])) then die("K neg"); fi;
if not ForAll(Cartesian(G, G), t -> ForAll(kplus(t[1], t[2], G), z -> t[2] in kplus(z, t[1], G))) then die("K rev"); fi;
ok("K: every element is its own and only negative; reversible");

# ---------------------------------------------------------------- F4 = GF(4) is a pleccative hyperfield
F := GF(4); w := Z(4); one := One(F);
if not (w^3 = one and w <> one and Characteristic(F) = 2) then die("F4 turn"); fi;
if not (-one = one) then die("F4 neg"); fi;
if Zero(F) = one + w or Zero(F) = one + w^2 then die("F4 cancel"); fi;
ok("F4: w^3 = 1, -1 = 1, and 1 + w, 1 + w^2 are not 0 (the turn never cancels)");

# ---------------------------------------------------------------- V: the general theorems
V := Concatenation([fail], Cartesian([0, 1], [0, 1, 2]));
vadd := function(x, y)
  if x = fail then return [y]; fi; if y = fail then return [x]; fi;
  if x[2] = y[2] then if x[1] = y[1] then return [x]; else return V; fi; fi;
  return [x, y];
end;
vmul := function(x, y) if x = fail or y = fail then return fail; fi;
  return [(x[1] + y[1]) mod 2, (x[2] + y[2]) mod 3]; end;
vneg := function(x) if x = fail then return fail; fi; return [1 - x[1], x[2]]; end;
o := [0, 0]; t := [0, 1];
if fail in vadd(o, t) or fail in vadd(o, vmul(t, t)) then die("V cancel"); fi;
six := [o, t, vmul(t, t), vneg(o), vmul(vneg(o), t), vmul(vneg(o), vmul(t, t))];
if Size(Set(six)) <> 6 then die("V six"); fi;
if not ForAll(V, x -> vneg(x) = vmul(vneg(o), x)) then die("V neg"); fi;
ok("V: turn never cancels 1, -x = (-1)x, and the six signs are distinct");

Print("\nall good.\n");
QUIT_GAP(0);
