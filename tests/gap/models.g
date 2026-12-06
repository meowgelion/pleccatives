# gap cross-checks for the compendium model audit and fixes
#   gap -q models.g
# signs: 1 = +, 2 = -, 3 = |   (a number is [sign, size]; [1, 0] is zero)
SizeScreen([200, 24]);
die := function(msg) Print("FAIL: ", msg, "\n"); QUIT_GAP(1); end;
ok := function(msg) Print("  ok   ", msg, "\n"); end;
S := [1..3];
Z0 := [1, 0];
nz := x -> (function() if x[2] = 0 then return Z0; fi; return x; end)();
comb := function(x, y)
  if x[2] = 0 then return nz(y); fi;
  if y[2] = 0 then return nz(x); fi;
  if x[1] = y[1] then return [x[1], x[2] + y[2]]; fi;
  if x[2] > y[2] then return [x[1], x[2] - y[2]]; fi;
  if y[2] > x[2] then return [y[1], y[2] - x[2]]; fi;
  return Z0;
end;
# cyclic exponent: + -> 0, | -> 1, - -> 2
ex := [0, 2, 1]; fromex := [1, 3, 2];
cmul := function(x, y)
  if x[2] = 0 or y[2] = 0 then return Z0; fi;
  return [fromex[((ex[x[1]] + ex[y[1]]) mod 3) + 1], x[2] * y[2]];
end;
pts := n -> Concatenation([Z0], Cartesian(S, [1..n]));

# ---------------------------------------------------------------- K: tropical F4
third := function(s, t) return Difference(S, [s, t])[1]; end;
kadd := function(x, y)
  if x[2] = 0 then return [nz(y)]; fi;
  if y[2] = 0 then return [nz(x)]; fi;
  if x[2] > y[2] then return [x]; fi;
  if y[2] > x[2] then return [y]; fi;
  if x[1] <> y[1] then return [[third(x[1], y[1]), x[2]]]; fi;
  return Concatenation([Z0], Cartesian(S, [1..x[2]-1]));
end;
kset := function(A, z) return Set(Concatenation(List(A, a -> kadd(a, z)))); end;
ksetl := function(x, B) return Set(Concatenation(List(B, b -> kadd(x, b)))); end;
P4 := pts(4);
if not ForAll(Cartesian(P4, P4, P4), t -> kset(kadd(t[1], t[2]), t[3]) = ksetl(t[1], kadd(t[2], t[3]))) then die("K assoc"); fi;
if not ForAll(Cartesian(P4, P4, P4), t -> (t[3] in kadd(t[1], t[2])) = (t[2] in kadd(t[1], t[3]))) then die("K rev"); fi;
if not ForAll(Cartesian(P4, P4), t -> (Z0 in kadd(t[1], t[2])) = (t[1] = t[2])) then die("K neg"); fi;
ok("K: associative, reversible, each element its own and only negative (sizes ≤ 4)");
# sign level is GF(4): + = 1, | = w, - = w^2
F := GF(4); w := Z(4); el := [w^0, w^2, w];
if not ForAll(Cartesian(S, S), t -> t[1] = t[2] or el[third(t[1], t[2])] = el[t[1]] + el[t[2]]) then die("F4 add"); fi;
if not ForAll(S, s -> el[s] + el[s] = Zero(F)) then die("F4 char 2"); fi;
if not ForAll(Cartesian(S, S), t -> el[cmul([t[1], 1], [t[2], 1])[1]] = el[t[1]] * el[t[2]]) then die("F4 mul"); fi;
ok("K's sign level is the field GF(4): distinct signs add to the third, x + x = 0, cyclic product = GF(4) product");

# ---------------------------------------------------------------- V: six signs
# a sign is [n, j] = (-1)^n * w^j ; 0 is [0, -1]
V := Concatenation([[0, -1]], Cartesian([0, 1], [0, 1, 2]));
vneg := x -> (function() if x[2] = -1 then return x; fi; return [1 - x[1], x[2]]; end)();
vadd := function(x, y)
  if x[2] = -1 then return [y]; fi;
  if y[2] = -1 then return [x]; fi;
  if x[2] = y[2] then
    if x[1] = y[1] then return [x]; fi;
    return V;
  fi;
  return Set([x, y]);
end;
vmul := function(x, y)
  if x[2] = -1 or y[2] = -1 then return [0, -1]; fi;
  return [(x[1] + y[1]) mod 2, (x[2] + y[2]) mod 3];
end;
vset := function(A, z) return Set(Concatenation(List(A, a -> vadd(a, z)))); end;
vsetl := function(x, B) return Set(Concatenation(List(B, b -> vadd(x, b)))); end;
if not ForAll(Cartesian(V, V, V), t -> vset(vadd(t[1], t[2]), t[3]) = vsetl(t[1], vadd(t[2], t[3]))) then die("V assoc"); fi;
if not ForAll(Cartesian(V, V), t -> ([0, -1] in vadd(t[1], t[2])) = (t[2] = vneg(t[1]))) then die("V neg"); fi;
if not ForAll(Cartesian(V, V, V), t -> (t[3] in vadd(t[1], t[2])) = (t[2] in vadd(t[3], vneg(t[1])))) then die("V rev"); fi;
if not ForAll(Cartesian(V, V, V), t -> t[1] = [0, -1] or
     Set(List(vadd(t[2], t[3]), u -> vmul(t[1], u))) = Set(vadd(vmul(t[1], t[2]), vmul(t[1], t[3])))) then die("V dist"); fi;
V6 := Filtered(V, x -> x[2] <> -1);
signgrp := Group(List(V6, x -> PermList(List(V6, y -> Position(V6, vmul(x, y))))));
if Size(signgrp) <> 6 or StructureDescription(signgrp) <> "C6" then die("C6"); fi;
ok("V: the 7-element sign hyperfield is associative, reversible, distributive, unique negatives; signs form C6");

# ---------------------------------------------------------------- multivalued product
subsets := Filtered(Combinations(S), c -> c <> []);
Hext := function(T, A, B) return Union(List(Cartesian(A, B), p -> T[p[1]][p[2]])); end;
check := function(T)
  local strict, weak, t, L, R;
  strict := true; weak := true;
  for t in Cartesian(S, S, S) do
    L := Hext(T, T[t[1]][t[2]], [t[3]]); R := Hext(T, [t[1]], T[t[2]][t[3]]);
    if L <> R then strict := false; fi;
    if Intersection(L, R) = [] then weak := false; return [false, false]; fi;
  od;
  return [strict, weak];
end;
# with + as 1: rows/cols of + fixed, H(-,|) = {+}, H(|,-) = {+,-}, free H(-,-), H(|,|)
res := List(Cartesian(subsets, subsets), c -> check([[[1],[2],[3]], [[2], c[1], [1]], [[3], [1,2], c[2]]]));
if Length(res) <> 49 or Number(res, r -> r[1]) <> 0 or Number(res, r -> r[2]) <> 16 then die("mv identity"); fi;
ok("multivalued product with + as 1: 49 completions, 0 strictly associative, 16 weakly associative");
# all completions of the two given entries (7^7 = 823543)
strict := 0; free := Difference(Cartesian(S, S), [[2, 3], [3, 2]]);
for vals in Tuples(subsets, 7) do
  T := [[0,0,0],[0,0,0],[0,0,0]]; T[2][3] := [1]; T[3][2] := [1, 2];
  for i in [1..7] do T[free[i][1]][free[i][2]] := vals[i]; od;
  if check(T)[1] then strict := strict + 1; fi;
od;
if strict <> 49 then die("mv all"); fi;
ok("all 823 543 completions: 49 strictly associative (none has + as 1)");
cyc := List(S, a -> List(S, b -> [cmul([a, 1], [b, 1])[1]]));
if not check(cyc)[1] or cyc[2][3] <> [1] or cyc[3][2] <> [1] then die("route 3"); fi;
ok("setting H(|,-) = {+} gives the cyclic table, strictly associative");

# ---------------------------------------------------------------- D
reach := function(P, N, Q)
  local out, u, v, w, rem, live;
  out := [];
  for u in [0..Minimum(P, N)] do for v in [0..Minimum(P - u, Q)] do for w in [0..Minimum(N - u, Q - v)] do
    rem := [P - u - v, N - u - w, Q - v - w];
    live := Filtered([1..3], i -> rem[i] > 0);
    if live = [] then AddSet(out, Z0); elif Length(live) = 1 then AddSet(out, [[1, 2, 3][live[1]], rem[live[1]]]); fi;
  od; od; od;
  return out;
end;
if reach(5, 4, 10) <> List([1, 3, 5, 7, 9], n -> [3, n]) then die("D"); fi;
ok("D: +5, -4, |10 can only become |1 |3 |5 |7 |9 (never |6)");
if comb(comb([1, 5], [2, 4]), [3, 10]) <> [3, 9] then die("D left"); fi;
ok("D: left to right gives |9");

# ---------------------------------------------------------------- H fix: pleccatives absorb
# elements: ["r", x] ordinary, ["q", b] pleccative of size b > 0
hmul := function(x, y)
  if x[1] = "r" and y[1] = "r" then return ["r", x[2] * y[2]]; fi;
  if (x[1] = "r" and x[2] = 0) or (y[1] = "r" and y[2] = 0) then return ["r", 0]; fi;
  return ["q", AbsInt(x[2]) * AbsInt(y[2])];
end;
hadd := function(x, y)
  if x[1] = "r" and y[1] = "r" then return ["r", x[2] + y[2]]; fi;
  if x[1] = "q" and y[1] = "q" then return ["q", x[2] + y[2]]; fi;
  if x[1] = "q" then return x; fi;
  return y;
end;
H := Concatenation(List([-4..4], x -> ["r", x]), List([1..4], b -> ["q", b]));
if not ForAll(Cartesian(H, H, H), t -> hmul(hmul(t[1], t[2]), t[3]) = hmul(t[1], hmul(t[2], t[3]))) then die("H assoc"); fi;
if not ForAll(Cartesian(H, H), t -> hmul(t[1], t[2]) = hmul(t[2], t[1])) then die("H comm"); fi;
if not ForAll(Cartesian(H, H, H), t -> hadd(hadd(t[1], t[2]), t[3]) = hadd(t[1], hadd(t[2], t[3]))) then die("H add"); fi;
if hmul(hadd(["r", 1], ["r", -1]), ["q", 1]) = hadd(hmul(["r", 1], ["q", 1]), hmul(["r", -1], ["q", 1])) then die("H dist?"); fi;
ok("H: addition associative; absorbing product associative and commutative; and (as proved) not distributive");

# ---------------------------------------------------------------- I fix
bal := function(p)
  local m;
  m := Minimum(p);
  return comb(comb([1, p[1] - m], [2, p[2] - m]), [3, p[3] - m]);
end;
icomb := p -> [bal(p), Minimum(p)];
piles := Cartesian([0..6], [0..6], [0..6]);
if not ForAll([0..9], r -> icomb([r, r, r]) = [Z0, r]) then die("I stip"); fi;
if not ForAll(Cartesian([0..6], [0..6]), t -> icomb([t[1], t[2], 0]) = [comb([1, t[1]], [2, t[2]]), 0]) then die("I two"); fi;
rotp := p -> [p[2], p[3], p[1]];
if not ForAll(piles, p -> icomb(rotp(p)) = [cmul([3, 1], bal(p)), Minimum(p)]) then die("I rot"); fi;
if not ForAll(Cartesian(piles, [0..3]), t -> icomb(t[2] * t[1]) = [nz([bal(t[1])[1], t[2] * bal(t[1])[2]]), t[2] * Minimum(t[1])]) then die("I scale"); fi;
ok("I: (+r,-r,|r) -> i*r; two signs -> ordinary sum; rotating and scaling piles act on (Balance, i*radius)");

# ---------------------------------------------------------------- R, S, O counterexamples
radd := function(x, y) return [(x[1] + y[1]) * (-1)^(x[2] + y[2]), x[2] * y[2]]; end;
rmul := function(x, y) return [x[1] * y[1] * (-1)^(x[2] + y[2]), x[2] * y[2]]; end;
if radd(radd([1,1],[1,0]),[1,0]) <> [-1,0] or radd([1,1],radd([1,0],[1,0])) <> [-3,0] or
   rmul(rmul([1,1],[1,1]),[1,0]) <> [-1,0] or rmul([1,1],rmul([1,1],[1,0])) <> [1,0] then die("R"); fi;
ok("R: the four counterexamples");
pl := function(x, b)
  if x = 0 then return [-b, b]; fi;
  if AbsInt(x) > b then return [x - SignInt(x) * b]; fi;
  if AbsInt(x) = b then return [0]; fi;
  return [x + SignInt(x) * b];
end;
if List([[5,3],[3,5],[5,5],[-5,3],[-3,5],[0,5],[1,2]], t -> pl(t[1], t[2])) <> [[2],[8],[0],[-2],[-8],[-5,5],[3]] then die("O"); fi;
if pl(pl(36, 19)[1], 18) = pl(pl(36, 18)[1], 19) then die("O comm"); fi;
ok("O: the seven examples; pleccations don't commute");

# ---------------------------------------------------------------- spiral grid
gmul := function(x, y) return [(x[1] + y[1]) mod 3, x[2] + y[2]]; end;
ang := x -> (2 * x[1] + x[2]) mod 6;
G := Cartesian([0..2], [-12..12]);
if not ForAll(Cartesian(G, G), t -> ang(gmul(t[1], t[2])) = (ang(t[1]) + ang(t[2])) mod 6) then die("spiral angle"); fi;
if not ForAll(Cartesian(G, G), t -> not (t[1][2] = t[2][2] and ang(t[1]) = ang(t[2])) or t[1] = t[2]) then die("collide"); fi;
ok("spiral: angles add under the cyclic product; no two pleccatives share a point");

Print("\nall good.\n");
QUIT_GAP(0);
