# the 6 ways to multiply 5 signs (distributive, with + as 1), up to relabelling
#   gap -q five_signs.g
SizeScreen([200, 24]);
LoadPackage("loops");
die := function(msg) Print("FAIL: ", msg, "\n"); QUIT_GAP(1); end;

# all 56 reduced latin squares of order 5 = distributive 5-sign multiplications with a 1
tables := [];
rows := Arrangements([1..5], 5);
rec_ := function(i, t)
  local r;
  if i > 5 then Add(tables, t); return; fi;
  for r in rows do
    if r[1] = i and ForAll([1..5], j -> ForAll(t, s -> s[j] <> r[j])) then
      rec_(i + 1, Concatenation(t, [r]));
    fi;
  od;
end;
rec_(2, [[1..5]]);
if Length(tables) <> 56 then die("56"); fi;
L := List(tables, LoopByCayleyTable);
reps := LoopsUpToIsomorphism(L);
if Length(reps) <> 6 then die("6 classes"); fi;

yn := b -> (function() if b then return "yes"; fi; return "no"; end)();
squaring_bijective := l -> Size(Set(List(Elements(l), x -> x * x))) = Size(l);
Print("| # | labelled copies | |Aut| | associative | commutative | power-assoc | diassoc | flexible | two-sided inverses | inverse property | squaring is a bijection |\n");
Print("|---|---|---|---|---|---|---|---|---|---|---|\n");
total := 0; r := 0; copies := 0;
for k in [1..6] do
  r := reps[k];
  copies := Number(L, l -> IsomorphismLoops(l, r) <> fail);
  total := total + copies;
  Print("| ", k, " | ", copies, " | ", Size(AutomorphismGroup(r)), " | ",
        yn(IsAssociative(r)), " | ", yn(IsCommutative(r)), " | ", yn(IsPowerAssociative(r)), " | ",
        yn(IsDiassociative(r)), " | ", yn(IsFlexible(r)), " | ", yn(HasTwosidedInverses(r)), " | ",
        yn(HasInverseProperty(r)), " | ", yn(squaring_bijective(r)), " |\n");
od;
if total <> 56 then die("copies sum"); fi;
if Number(reps, IsAssociative) <> 1 then die("one group"); fi;
if Number(reps, IsCommutative) <> 1 or not ForAll(Filtered(reps, IsCommutative), IsAssociative) then die("comm"); fi;
Print("  ok   the only commutative one is the cyclic group C5: for 5 signs, commutative forces associative\n");
if Number(reps, l -> IsPowerAssociative(l) and not IsAssociative(l)) <> 1 then die("pa"); fi;
Print("  ok   exactly one non-associative class still has well-defined powers (power-associative)\n");
Print("\nall good.\n");
QUIT_GAP(0);
