\\ pari/gp checks for reciprocals, fractions, powers and roots (cyclic product)
\\   gp -q powers.gp       (or: python3 run.py powers.gp)
\\ a number is [k, a]: sign k (0 = +, 1 = |, 2 = -) and rational size a, [0, 0] is zero.
\\ the cyclic product is the product in Q(w), w^2 + w + 1 = 0, through x -> a*w^k,
\\ so products, inverses and roots below come from pari's number field code.
chk(c, msg) = if(!c, error(Str("FAIL: ", msg)), print("  ok   ", msg));
W = Mod(w, w^2 + w + 1);
nf = nfinit(w^2 + w + 1);
mk(k, a) = if(a == 0, [0, 0], [k % 3, a]);
emb(x) = x[2] * W^x[1];
\\ back from Q(w): a*w^k with a > 0 rational, or 0 if it's on no ray
unemb(z) = {
  my(q);
  if(z == 0, return([0, 0]));
  for(k = 0, 2, q = simplify(lift(z / W^k)); if(type(q) != "t_POL" && q > 0, return([k, q])));
  0;
}
mul(x, y) = unemb(emb(x) * emb(y));
recip(x) = unemb(1 / emb(x));
dv(x, y) = unemb(emb(x) / emb(y));
comb(x, y) = {
  if(x[2] == 0, return(y)); if(y[2] == 0, return(x));
  if(x[1] == y[1], return([x[1], x[2] + y[2]]));
  if(x[2] > y[2], return(mk(x[1], x[2] - y[2])));
  if(y[2] > x[2], return(mk(y[1], y[2] - x[2])));
  [0, 0];
}
rn(nz) = {
  my(a);
  until(a != 0 || !nz, a = random(31) / (random(30) + 1));
  mk(random(3), a);
}

recip_checks() = {
  my(ok = 1, grid = List(), x, ys);
  chk(recip([1, 2]) == [2, 1/2] && recip([2, 2]) == [1, 1/2], "1/|2 = −½ and 1/−2 = |½");
  for(k = 0, 2, for(p = 1, 6, for(q = 1, 6, listput(grid, mk(k, p / q)))));
  grid = Set(grid);
  for(i = 1, #grid,
    x = grid[i];
    ys = select(y -> mul(x, y) == [0, 1], grid);
    if(ys != select(y -> y == recip(x), grid), ok = 0);
    if(recip(x) != [(-x[1]) % 3, 1 / x[2]], ok = 0));
  chk(ok, "1/x is the inverse in Q(w), (inverse sign, 1/size), and the only y with xy = +1");
}
recip_checks();

frac_checks() = {
  my(ok = 1, a, b, c, d, small, nz, e, eqs = 0);
  setrand(11);
  for(i = 1, 20000,
    a = rn(0); b = rn(0); c = rn(0);
    if(mul(a, comb(b, c)) != comb(mul(a, b), mul(a, c)), ok = 0));
  chk(ok, "x(y ⊙ z) = xy ⊙ xz on 20 000 random triples");
  for(i = 1, 30000,
    a = rn(0); b = rn(1); c = rn(0); d = rn(1);
    if(comb(dv(a, b), dv(c, d)) != dv(comb(mul(a, d), mul(b, c)), mul(b, d)), ok = 0));
  small = concat([[0, 0]], concat(vector(3, k, vector(5, n, [k - 1, n]))));
  nz = select(x -> x != [0, 0], small);
  foreach(small, a, foreach(nz, b, foreach(small, c, foreach(nz, d,
    e = (dv(a, b) == dv(c, d)); eqs += e;
    if(e != (mul(a, d) == mul(b, c)), ok = 0)))));
  chk(ok, Str("a/b ⊙ c/d = (ad ⊙ bc)/(bd) on 30 000 random fractions; a/b = c/d iff ad = bc (",
    eqs, " equal pairs)"));
  chk(dv([1, 3], [2, 2]) == [2, 3/2], "|3 / −2 = −3/2");
}
frac_checks();

pow_checks() = {
  my(ok = 1, x);
  for(k = 0, 2, for(p = 1, 6, for(q = 1, 6, x = mk(k, p / q);
    for(n = 0, 9, if(unemb(emb(x)^n) != mk(k * n, (p / q)^n), ok = 0)))));
  chk(ok, "(s·a)^n = s^n · a^n");
}
pow_checks();

\\ roots of x^n - y in Q(w) from nfroots, then keep the ones on a ray
root_checks() = {
  my(ok = 1, y, r, want);
  for(n = 1, 9, for(k = 0, 2, foreach([1, 2, 3, 1/2, 2/3], b,
    y = mk(k, b^n);
    r = select(z -> unemb(Mod(z, w^2 + w + 1)) != 0,
      nfroots(nf, 'x^n - lift(emb(y))));
    want = if(n % 3, 1, if(k == 0, 3, 0));
    if(#r != want, ok = 0))));
  chk(ok, "x^n = y over Q(w): 1 root on the rays if 3 ∤ n; if 3 | n, 3 for positive y, 0 otherwise");
  r = nfroots(nf, 'x^2 - lift(emb([2, 4])));
  chk(#r == 2 && #select(z -> unemb(Mod(z, w^2 + w + 1)) != 0, r) == 1
      && unemb(Mod(select(z -> unemb(Mod(z, w^2 + w + 1)) != 0, r)[1], w^2 + w + 1)) == [1, 2],
    "x² = −4 has two roots in Q(w), and the one on a ray is |2");
}
root_checks();

rat_checks() = {
  my(ok = 1);
  for(k = 0, 2, if((3 * k) % 3, ok = 0));
  for(k = 0, 2, for(p = 0, 11, for(q = 1, 11, if(q % 3,
    if((k * p * q * q) % 3 != (k * p) % 3, ok = 0)))));
  chk(ok, "every cube is positive (no |^(1/3)); s^(p/q) has sign s^(pq) when 3 ∤ q");
}
rat_checks();
