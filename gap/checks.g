# independent checks with gap (computational group theory system)
#   gap -q checks.g
# signs are numbered 1 = +, 2 = -, 3 = |

SizeScreen([200, 24]);
die := function(msg) Print("FAIL: ", msg, "\n"); QUIT_GAP(1); end;
ok := function(msg) Print("  ok   ", msg, "\n"); end;

S := [1..3];
swap := [1, 3, 2];                     # swap - and |, keep +
ray_order := [1, 3, 2];                # cyclic exponent order + | -

# ---------------------------------------------------------------- pleccative addition
# a number is [sign, size]; [1, 0] is zero
comb := function(x, y)
  if x[2] = 0 then return y; fi;
  if y[2] = 0 then return x; fi;
  if x[1] = y[1] then return [x[1], x[2] + y[2]]; fi;
  if x[2] > y[2] then return [x[1], x[2] - y[2]]; fi;
  if y[2] > x[2] then return [y[1], y[2] - x[2]]; fi;
  return [1, 0];
end;
pts := Concatenation([[1, 0]], List(Cartesian(S, [1..3]), c -> c));

# ---------------------------------------------------------------- every sign table
table := v -> [v{[1..3]}, v{[4..6]}, v{[7..9]}];
is_latin := t -> ForAll(t, r -> Set(r) = S) and ForAll(S, j -> Set(List(t, r -> r[j])) = S);
has_one := t -> t[1] = [1, 2, 3] and List(t, r -> r[1]) = [1, 2, 3];
is_assoc := t -> ForAll(Cartesian(S, S, S), a -> t[t[a[1]][a[2]]][a[3]] = t[a[1]][t[a[2]][a[3]]]);
is_twins := t -> ForAll(Cartesian(S, S), a -> swap[t[a[1]][a[2]]] = t[swap[a[1]]][swap[a[2]]]);
tmul := function(t, x, y)
  if x[2] = 0 or y[2] = 0 then return [1, 0]; fi;
  return [t[x[1]][y[1]], x[2] * y[2]];
end;
is_dist := t -> ForAll(Cartesian(pts, pts, pts), a ->
    tmul(t, a[1], comb(a[2], a[3])) = comb(tmul(t, a[1], a[2]), tmul(t, a[1], a[3])) and
    tmul(t, comb(a[2], a[3]), a[1]) = comb(tmul(t, a[2], a[1]), tmul(t, a[3], a[1])));

all := List(Tuples(S, 9), table);
if Length(all) <> 19683 then die("table count"); fi;
dist := Filtered(all, is_dist);
latin := Filtered(all, is_latin);
if Length(dist) <> 12 or Set(dist) <> Set(latin) then die("distributive = latin"); fi;
ok("19683 tables; the distributive ones are exactly the 12 latin squares");

ones := Filtered(all, has_one);
cyclic := [[1, 2, 3], [2, 3, 1], [3, 1, 2]];
if Length(ones) <> 81 then die("81"); fi;
if Filtered(ones, is_dist) <> [cyclic] then die("cyclic unique"); fi;
ok("with + as 1, the only distributive table is the cyclic one");
assoc1 := Filtered(ones, is_assoc);
if Length(assoc1) <> 11 or Number(assoc1, t -> not is_twins(t)) <> 8 then die("11 / 8"); fi;
ok("81 tables with + as 1: 11 associative, 8 of those break the |/- mirror");
if Number(dist, is_twins) <> 4 or Number(dist, is_assoc) <> 3 then die("4 twins / 3 assoc"); fi;
ok("of the 12 distributive tables: 3 associative (the three ways to label Z/3), 4 keep the mirror");

# the cyclic table really is Z/3, and its only nontrivial automorphism is the |/- swap
auts := Filtered(AsList(SymmetricGroup(3)), p -> ForAll(Cartesian(S, S),
          a -> cyclic[a[1]^p][a[2]^p] = cyclic[a[1]][a[2]]^p));
if Size(auts) <> 2 or not (1,2,3)^0 in auts or not ForAny(auts, p -> 2^p = 3 and 3^p = 2) then die("aut"); fi;
ok("automorphisms of the cyclic table: identity and the |/- swap (the mirror)");
if StructureDescription(Group(PermList(cyclic[2]))) <> "C3" then die("C3"); fi;
ok("multiplying by - (or |) generates C3");

# ---------------------------------------------------------------- loops of order n
# distributive multiplications with + as 1 = latin squares with a 1 (reduced latin squares)
loop_tables := function(n)
  local rows, rec_, c;
  rows := Arrangements([1..n], n);
  c := [];
  rec_ := function(i, t)
    local r;
    if i > n then Add(c, t); return; fi;
    for r in rows do
      if r[1] = i and ForAll([1..n], j -> ForAll(t, s -> s[j] <> r[j])) then
        rec_(i + 1, Concatenation(t, [r]));
      fi;
    od;
  end;
  rec_(2, [[1..n]]);
  return c;
end;
counts := List([2..5], n -> Length(loop_tables(n)));
if counts <> [1, 1, 4, 56] then die("loop counts"); fi;
ok(Concatenation("loops with a fixed identity, n = 2..5: ", String(counts)));

if LoadPackage("loops") = true then
  # the 56 labelled loops of order 5 fall into 6 isomorphism classes, 5 of them non-associative
  L5 := List(loop_tables(5), t -> LoopByCayleyTable(t));
  classes := LoopsUpToIsomorphism(L5);
  if Length(classes) <> 6 or Number(classes, l -> not IsAssociative(l)) <> 5 then die("order 5 classes"); fi;
  if Length(LoopsUpToIsomorphism(List(loop_tables(4), t -> LoopByCayleyTable(t)))) <> 2 then die("order 4"); fi;
  ok("LOOPS package: those are 2 loops of order 4 and 6 of order 5 up to isomorphism; 5 of the 6 are non-associative");
fi;

# ---------------------------------------------------------------- the circulant / group ring
G := CyclicGroup(IsPermGroup, 3);
g := G.1;
QG := GroupRing(Rationals, G);
e := Embedding(G, QG);
one := One(QG);
gg := g^e;
if (one + gg + gg^2) * (one - gg) <> Zero(QG) then die("zero divisor"); fi;
if gg^3 <> one then die("p^3"); fi;
ok("in the group ring Q[C3]: p³ = 1 and (1 + p + p²)(1 − p) = 0, so not everything divides");

# ---------------------------------------------------------------- arms addition is symmetric under all of S3
relabel := function(p, x) if x[2] = 0 then return [1, 0]; fi; return [x[1]^p, x[2]]; end;
if not ForAll(AsList(SymmetricGroup(3)), p -> ForAll(Cartesian(pts, pts), a ->
     relabel(p, comb(a[1], a[2])) = comb(relabel(p, a[1]), relabel(p, a[2])))) then die("S3"); fi;
ok("all 6 relabellings of the signs are symmetries of pleccative addition");

# the associator theorem, sizes up to 4
pts4 := Concatenation([[1, 0]], Cartesian(S, [1..4]));
if not ForAll(Cartesian(pts4, pts4, pts4), a ->
     (comb(comb(a[1], a[2]), a[3]) <> comb(a[1], comb(a[2], a[3]))) =
     (a[1][2] > 0 and a[2][2] > 0 and a[3][2] > 0 and Size(Set([a[1][1], a[2][1], a[3][1]])) = 3
      and a[2][2] < a[1][2] + a[3][2])) then die("associator"); fi;
ok("brackets matter iff three rays and middle < outer sum (sizes ≤ 4)");

Print("\nall good.\n");
QUIT_GAP(0);
