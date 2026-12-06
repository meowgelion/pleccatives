\\ pari/gp cross-check for polynomials over K (gunn's theorem on our cases)
\\   python3 ../python/check_poly_k.py first (it writes poly_k_cases.gp), then
\\ note: a coefficient is the integer 0 or a vector [j, e]. test the type, because pari says [0, 0] == 0.
\\   gp -q poly_k.gp       (or: python3 run.py poly_k.gp)
\\ python found each multiplicity by searching quotients in K. here pari computes the
\\ initial form over F4 = ffgen(4) and its root multiplicity with valuation().
read("poly_k_cases.gp");
g = ffgen(2^2, 'g);
chk(c, msg) = if(!c, error(Str("FAIL: ", msg)), print("  ok   ", msg));
initial(cs, a) = {
  my(v = vector(#cs, i, if(type(cs[i]) == "t_INT", -oo, cs[i][2] + (i - 1) * a[2])), top = vecmax(v));
  sum(i = 1, #cs, if(type(cs[i]) != "t_INT" && v[i] == top, g^cs[i][1] * x^(i - 1), 0));
}
check_cases() = {
  my(bad = 0, f, r);
  for(k = 1, #cases,
    f = initial(cases[k][1], cases[k][2]); r = g^cases[k][2][1];
    if(subst(f, x, r) != 0 || valuation(f, x - r) != cases[k][3], bad++));
  chk(bad == 0, Str("all ", #cases, " roots: python's K multiplicity = pari's F4 multiplicity of the initial form"));
}
check_cases();
cube() = {
  my(f = x^3 + 1);
  chk(subst(f, x, g^0) == 0 && subst(f, x, g) == 0 && subst(f, x, g^2) == 0 && factor(f * g^0)[,2] == [1, 1, 1]~,
    "x^3 + 1 = (x + 1)(x + w)(x + w^2) over F4, so each ray at size 1 is a simple root");
}
cube();
print("\nall good.");
