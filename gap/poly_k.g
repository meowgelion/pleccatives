# gap cross-check for polynomials over K (gunn's theorem on our cases)
#   python3 ../python/check_poly_k.py first (it writes poly_k_cases.g), then gap -q poly_k.g
Read("poly_k_cases.g");
die := function(msg) Print("FAIL: ", msg, "\n"); QUIT_GAP(1); end;
x := Indeterminate(GF(4), "x"); w := Z(4);
initial := function(cs, a)
  local v, top, f, i;
  v := List([1..Length(cs)], i -> fail);
  for i in [1..Length(cs)] do if cs[i] <> 0 then v[i] := cs[i][2] + (i - 1) * a[2]; fi; od;
  top := Maximum(Filtered(v, t -> t <> fail));
  f := Zero(x);
  for i in [1..Length(cs)] do if v[i] = top then f := f + w^cs[i][1] * x^(i - 1); fi; od;
  return f;
end;
multiplicity := function(f, r)
  local m, q;
  m := 0;
  while Value(f, r) = Zero(GF(4)) do
    q := QuotientRemainder(f, x - r); f := q[1]; m := m + 1;
  od;
  return m;
end;
for c in cases do
  if multiplicity(initial(c[1], c[2]), w^c[2][1]) <> c[3] then die("multiplicity"); fi;
od;
Print("  ok   all ", Length(cases), " roots: python's K multiplicity = gap's F4 multiplicity of the initial form\n");
Print("\nall good.\n");
QUIT_GAP(0);
