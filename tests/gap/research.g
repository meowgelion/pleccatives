# gap cross-checks for the newer research: tropical pleccatives, sums of many terms
# in K, and three numbers landing on the sphere.
#   gap -q research.g
SizeScreen([200, 24]);
die := function(msg) Print("FAIL: ", msg, "\n"); QUIT_GAP(1); end;
ok := function(msg) Print("  ok   ", msg, "\n"); end;
S := [1..3]; Z0 := [1, 0];
mk := function(s, r) if r = 0 then return Z0; fi; return [s, r]; end;
G := Set(List(Cartesian(S, [0..4]), c -> mk(c[1], c[2])));

# ---------------------------------------------------------------- tropical pleccatives
tplus := function(x, y, cand)
  if x[2] > y[2] then return [x]; fi;
  if y[2] > x[2] then return [y]; fi;
  if x[2] = 0 or x[1] = y[1] then return [x]; fi;
  return Set(Concatenation([x, y], Filtered(cand, c -> c[2] < x[2])));
end;
closed := function(xs, cand)
  local m, T;
  m := Maximum(List(xs, x -> x[2]));
  if m = 0 then return [Z0]; fi;
  T := Set(List(Filtered(xs, x -> x[2] = m), x -> x[1]));
  if Size(T) = 1 then return [[T[1], m]]; fi;
  return Set(Concatenation(List(T, s -> [s, m]), Filtered(cand, c -> c[2] < m)));
end;
for x in G do for y in G do for z in G do
  L := Set(Concatenation(List(tplus(x, y, G), v -> tplus(v, z, G))));
  R := Set(Concatenation(List(tplus(y, z, G), v -> tplus(x, v, G))));
  if L <> R or L <> closed([x, y, z], G) then die("tropical"); fi;
od; od; od;
ok(Concatenation("tropical pleccatives: both bracketings = closed form, all ", String(Size(G)^3), " triples"));
if not (Z0 in tplus([1, 1], [2, 1], G) and Z0 in tplus([1, 1], [3, 1], G)) then die("two cancellers"); fi;
ok("tropical pleccatives: +1 cancels both -1 and |1");

# ---------------------------------------------------------------- K, many terms
third := function(s, t) return Difference(S, [s, t])[1]; end;
kplus := function(x, y, cand)
  if x[2] > y[2] then return [x]; fi;
  if y[2] > x[2] then return [y]; fi;
  if x[2] = 0 then return [Z0]; fi;
  if x[1] <> y[1] then return [[third(x[1], y[1]), x[2]]]; fi;
  return Filtered(cand, c -> c[2] < x[2]);
end;
f4 := function(p, q)
  if p = 0 then return q; fi; if q = 0 then return p; fi;
  if p = q then return 0; fi; return third(p, q);
end;
kclosed := function(xs, cand)
  local m, sg, x;
  m := Maximum(List(xs, x -> x[2])); sg := 0;
  for x in xs do if m > 0 and x[2] = m then sg := f4(sg, x[1]); fi; od;
  if sg = 0 then return Filtered(cand, c -> c[2] < m or c = Z0); fi;
  return [[sg, m]];
end;
rs := RandomSource(IsMersenneTwister, 3);
for i in [1..3000] do
  xs := List([1..Random(rs, [1..5])], j -> Random(rs, G));
  acc := [Z0];
  for x in xs do acc := Set(Concatenation(List(acc, a -> kplus(a, x, G)))); od;
  if acc <> Set(kclosed(xs, G)) then die("K many terms"); fi;
od;
ok("K: the hypersum of 3000 random lists (1..5 terms) = top size + F4 sum of the top signs (lean's ksum_iff)");

# ---------------------------------------------------------------- three on the sphere
comb := function(x, y)
  if x[2] = 0 then return y; fi;
  if y[2] = 0 then return x; fi;
  if x[1] = y[1] then return [x[1], x[2] + y[2]]; fi;
  if x[2] > y[2] then return mk(x[1], x[2] - y[2]); fi;
  if y[2] > x[2] then return mk(y[1], y[2] - x[2]); fi;
  return Z0;
end;
td := function(x, y)
  if x[2] = 0 or y[2] = 0 or x[1] = y[1] then return AbsoluteValue(x[2] - y[2]); fi;
  return x[2] + y[2];
end;
bal := function(p) local m; m := Minimum(p);
  return comb(comb(mk(1, p[1] - m), mk(2, p[2] - m)), mk(3, p[3] - m)); end;
n := 0;
for a in [1..9] do for b in [1..9] do for c in [1..9] do
  for xs in PermutationsList([[1, a], [2, b], [3, c]]) do
    for res in [comb(comb(xs[1], xs[2]), xs[3]), comb(xs[1], comb(xs[2], xs[3]))] do
      n := n + 1;
      if td(res, bal([a, b, c])) <> Minimum(a, b, c) then die("sphere"); fi;
    od;
  od;
od; od; od;
ok(Concatenation("three numbers on three rays land on the sphere: all ", String(n), " bracketings with sizes 1..9"));
Print("\nall good.\n");
QUIT_GAP(0);
