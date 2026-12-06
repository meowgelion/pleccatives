\\ pari/gp cross-checks for the compendium model audit and fixes
\\   gp -q models.gp        (or: python3 run.py models.gp)
\\ signs: 1 = +, 2 = -, 3 = |   ; a number is [sign, size], [1, 0] is zero
default(realprecision, 60);
chk(c, msg) = if(!c, error(Str("FAIL: ", msg)), print("  ok   ", msg));
comb(x, y) = {
  if(x[2] == 0, return(if(y[2] == 0, [1, 0], y)));
  if(y[2] == 0, return(x));
  if(x[1] == y[1], return([x[1], x[2] + y[2]]));
  if(x[2] > y[2], return([x[1], x[2] - y[2]]));
  if(y[2] > x[2], return([y[1], y[2] - x[2]]));
  [1, 0];
}
ex = [0, 2, 1];
fromex = [1, 3, 2];
cmul(x, y) = if(x[2] == 0 || y[2] == 0, [1, 0], [fromex[(ex[x[1]] + ex[y[1]]) % 3 + 1], x[2] * y[2]]);

\\ ---------------------------------------------------------------- spiral (complex, 60 digits)
w = exp(2 * Pi * I / 3);
k = 2 * Pi / log(2);
pt(j, a) = w^j * a * exp(I * k * log(a));
twist(z) = z * exp(I * k * log(abs(z)));
spiral_checks() = {
  my(ok, a, b, j, l, z1, z2, z);
  setrand(7); ok = 1;
  for(n = 1, 300,
    a = random(10^6) / 10^5 + 1/10; b = random(10^6) / 10^5 + 1/10; j = random(3); l = random(3);
    if(abs(pt(j, a) * pt(l, b) - pt((j + l) % 3, a * b)) > 10^-50 * a * b, ok = 0));
  chk(ok, "spiral: the cyclic product is exactly complex multiplication of the points (60 digits)");
  ok = 1;
  for(n = 1, 300,
    z1 = (random(2001) - 1000) / 100 + I * (random(2001) - 1000) / 100;
    z2 = (random(2001) - 1000) / 100 + I * (random(2001) - 1000) / 100;
    if(z1 != 0 && z2 != 0 && abs(twist(z1 * z2) - twist(z1) * twist(z2)) > 10^-45 * abs(z1 * z2), ok = 0));
  chk(ok, "spiral: the twist z -> z |z|^(ik) is multiplicative");
  ok = 1;
  for(n = -3, 3,
    z = pt(0, 2^n); if(abs(imag(z)) > 10^-50 || real(z) <= 0, ok = 0);
    z = pt(1, 2^(n + 2/3)); if(abs(imag(z)) > 10^-50 || real(z) <= 0, ok = 0);
    z = pt(2, 2^(n + 1/3)); if(abs(imag(z)) > 10^-50 || real(z) <= 0, ok = 0);
    z = pt(0, 2^(n + 1/2)); if(abs(imag(z)) > 10^-50 || real(z) >= 0, ok = 0));
  chk(ok, "spiral: + crosses the positive axis at 2^n, | at 2^(n+2/3), - at 2^(n+1/3); + the negative axis at 2^(n+1/2)");
  chk(abs(pt(1, 1)^2 - pt(1, 1)) > 1/2, "spiral: |1 is not idempotent (|1 x |1 = -1), as the obstruction forces");
}
spiral_checks();

\\ ---------------------------------------------------------------- V: laurent series
sig(f) = my(v = valuation(f, t)); [sign(polcoef(f, v, t)), v % 3];
vadd(x, y) = {
  if(x[2] == y[2], if(x[1] == y[1], return(Set([x])), return("all")));
  Set([x, y]);
}
rser() = my(v = random(9) - 4, s = 2 * random(2) - 1); s * (random(9) + 1) * t^v * (1 + sum(i = 1, 4, (random(11) - 5) * t^i)) + O(t^(v + 8));
v_checks() = {
  my(ok, f, g, a, b, c, s, seen, h);
  ok = 1;
  for(n = 1, 400,
    f = rser(); g = rser(); a = sig(f); b = sig(g); c = sig(f * g);
    if(c != [a[1] * b[1], (a[2] + b[2]) % 3], ok = 0));
  chk(ok, "V: the sign of a product of laurent series is the product of the signs (400 random pairs)");
  ok = 1;
  for(n = 1, 400,
    f = rser(); g = rser();
    if(f + g != 0 && valuation(f + g, t) < min(valuation(f, t), valuation(g, t)) + 4,
      s = vadd(sig(f), sig(g));
      if(s != "all" && !setsearch(s, sig(f + g)), ok = 0)));
  chk(ok, "V: the sign of every sum is one the sign table allows");
  seen = Set();
  for(e = 1, 3, for(sg = 0, 1,
    h = (1 + (2 * sg - 1) * t^e + O(t^10)) - 1;
    seen = setunion(seen, Set([sig(h)]))));
  chk(#seen == 6, "V: cancelling +1 against -1 can leave any of the six signs (the table's 'everything')");
}
v_checks();

\\ ---------------------------------------------------------------- K: the sign level is GF(4)
g4 = ffgen(2^2, 'g);
el = [g4^0, g4^2, g4];
third(s, u) = setminus(Set([1, 2, 3]), Set([s, u]))[1];
k_checks() = {
  my(ok = 1);
  for(s = 1, 3, for(u = 1, 3,
    if(s != u && el[third(s, u)] != el[s] + el[u], ok = 0);
    if(el[cmul([s, 1], [u, 1])[1]] != el[s] * el[u], ok = 0));
    if(el[s] + el[s] != 0, ok = 0));
  chk(ok, "K: sign level is GF(4) (distinct signs add to the third, x + x = 0, cyclic product = field product)");
}
k_checks();

\\ ---------------------------------------------------------------- D
reach(P, N, Q) = {
  my(out = List(), r, live);
  for(u = 0, min(P, N), for(v = 0, min(P - u, Q), for(x = 0, min(N - u, Q - v),
    r = [P - u - v, N - u - x, Q - v - x];
    live = select(z -> z > 0, r, 1);
    if(#live == 0, listput(out, [1, 0]), if(#live == 1, listput(out, [live[1], r[live[1]]]))))));
  Set(out);
}
chk(reach(5, 4, 10) == Set(vector(5, i, [3, 2 * i - 1])), "D: +5, -4, |10 can only become |1 |3 |5 |7 |9 (never |6)");

\\ ---------------------------------------------------------------- H fix, with real (rational) sizes
hmul(x, y) = {
  if(x[1] == "r" && y[1] == "r", return(["r", x[2] * y[2]]));
  if((x[1] == "r" && x[2] == 0) || (y[1] == "r" && y[2] == 0), return(["r", 0]));
  ["q", abs(x[2]) * abs(y[2])];
}
rnd() = if(random(2), ["r", (random(41) - 20) / (random(7) + 1)], ["q", (random(40) + 1) / (random(7) + 1)]);
h_checks() = {
  my(ok = 1, x, y, z);
  for(n = 1, 2000, x = rnd(); y = rnd(); z = rnd(); if(hmul(hmul(x, y), z) != hmul(x, hmul(y, z)), ok = 0));
  chk(ok, "H: the absorbing product is associative with rational sizes too (2000 random triples)");
}
h_checks();

\\ ---------------------------------------------------------------- I fix, with rational piles and scalings
bal(p) = my(m = vecmin(p)); comb(comb([1, p[1] - m], [2, p[2] - m]), [3, p[3] - m]);
icomb(p) = [bal(p), vecmin(p)];
i_checks() = {
  my(ok = 1, p, c, b, want);
  for(n = 1, 2000,
    p = vector(3, i, random(50) / (random(9) + 1)); c = (random(30) + 1) / (random(7) + 1);
    b = bal(p); want = [if(b[2] == 0, [1, 0], [b[1], c * b[2]]), c * vecmin(p)];
    if(icomb(c * p) != want, ok = 0);
    if(icomb([p[2], p[3], p[1]]) != [cmul([3, 1], b), vecmin(p)], ok = 0));
  chk(ok, "I: (Balance, i*radius) commutes with rational scaling and with rotating the signs (real sizes)");
  chk(icomb([7/3, 7/3, 7/3]) == [[1, 0], 7/3], "I: (+r, -r, |r) -> i*r for rational r");
}
i_checks();

\\ ---------------------------------------------------------------- R, O with real numbers
radd(x, y) = [(x[1] + y[1]) * (-1)^(x[2] + y[2]), x[2] * y[2]];
chk(radd(radd([sqrt(2), 1], [Pi, 0]), [1, 0]) != radd([sqrt(2), 1], radd([Pi, 0], [1, 0])), "R: non-associative with irrational entries too");
pl(x, b) = if(x == 0, [-b, b], if(abs(x) > b, [x - sign(x) * b], if(abs(x) == b, [0], [x + sign(x) * b])));
chk(abs(pl(3 + 10^-40, 3)[1]) < 10^-39 && abs(pl(3 - 10^-40, 3)[1] - 6) < 10^-39, "O: jumps at x = b (about 0 just above, about 2b just below)");

print("\nall good.");
