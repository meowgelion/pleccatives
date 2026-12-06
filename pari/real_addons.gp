\\ pari/gp cross-checks for the mathlib add-on (real sizes)
\\   gp -q real_addons.gp       (or: python3 run.py real_addons.gp)
\\ signs: 1 = +, 2 = -, 3 = |   ; a number is [sign, size], [1, 0] is zero
default(realprecision, 60);
chk(c, msg) = if(!c, error(Str("FAIL: ", msg)), print("  ok   ", msg));
mk(s, r) = if(r == 0, [1, 0], [s, r]);
comb(x, y) = {
  if(x[2] == 0, return(y)); if(y[2] == 0, return(x));
  if(x[1] == y[1], return([x[1], x[2] + y[2]]));
  if(x[2] > y[2], return(mk(x[1], x[2] - y[2])));
  if(y[2] > x[2], return(mk(y[1], y[2] - x[2])));
  [1, 0];
}
pred(x, y, z) = !(#Set([x[1], y[1], z[1]]) == 3 && x[2] > 0 && y[2] > 0 && z[2] > 0 && y[2] < x[2] + z[2]);
\\ approximate equality for t_REAL sizes
near(x, y) = (x[2] < 10^-40 && y[2] < 10^-40) || (x[1] == y[1] && abs(x[2] - y[2]) < 10^-40);
realcomb(x, y) = {
  if(x[2] == 0, return(y)); if(y[2] == 0, return(x));
  if(x[1] == y[1], return([x[1], x[2] + y[2]]));
  if(x[2] > y[2], return([x[1], x[2] - y[2]]), return([y[1], y[2] - x[2]]));
}
assoc_checks() = {
  my(ok = 1, x, y, z);
  setrand(2026);
  for(i = 1, 30000,
    x = mk(random(3) + 1, random(37) / (random(12) + 1));
    y = mk(random(3) + 1, random(37) / (random(12) + 1));
    z = mk(random(3) + 1, random(37) / (random(12) + 1));
    if((comb(comb(x, y), z) == comb(x, comb(y, z))) != pred(x, y, z), ok = 0));
  chk(ok, "associator theorem on 30 000 random rational triples");
  ok = 1;
  for(i = 1, 30000,
    x = [random(3) + 1, random(1.) * 10]; y = [random(3) + 1, random(1.) * 10];
    z = [random(3) + 1, random(1.) * 10];
    if(near(realcomb(realcomb(x, y), z), realcomb(x, realcomb(y, z))) != pred(x, y, z), ok = 0));
  chk(ok, "associator theorem on 30 000 random 60-digit real triples (no rationals)");
}
assoc_checks();

\\ halving: of(s, a) = of(s, a/2) + of(s, a/2), the step that kills every associative shadow
halving() = chk(vector(200, i, my(a = random(1.) * 100); realcomb([1, a / 2], [1, a / 2]) == [1, a]) == vector(200, i, 1), "halving: +a = (+a/2) + (+a/2) for real a, so the real envelope is trivial");
halving();

\\ ---------------------------------------------------------------- hypersum ball, rationals
inhyper(p, x) = {
  my(r = [0, 0, 0], P, N, Q);
  if(x[2] > 0, r[x[1]] = x[2]);
  P = p[1] - r[1]; N = p[2] - r[2]; Q = p[3] - r[3];
  P + N - Q >= 0 && P + Q - N >= 0 && N + Q - P >= 0;
}
bal(p) = my(m = vecmin(p)); comb(comb(mk(1, p[1] - m), mk(2, p[2] - m)), mk(3, p[3] - m));
td(x, y) = if(x[2] == 0 || y[2] == 0 || x[1] == y[1], abs(x[2] - y[2]), x[2] + y[2]);
ball_checks() = {
  my(ok = 1, p, x);
  for(i = 1, 20000,
    p = vector(3, j, random(37) / (random(12) + 1));
    x = mk(random(3) + 1, random(37) / (random(12) + 1));
    if(inhyper(p, x) != (td(x, bal(p)) <= vecmin(p)), ok = 0);
    if(!inhyper(p, bal(p)), ok = 0));
  chk(ok, "ball theorem and 'Balance always reachable' on 20 000 random rational piles");
}
ball_checks();

\\ ---------------------------------------------------------------- model I with real scalings
rot = [3, 1, 2];  \\ + -> |, - -> +, | -> -
i_checks() = {
  my(ok = 1, p, k, b, r);
  for(i = 1, 20000,
    p = vector(3, j, random(37) / (random(12) + 1)); k = (random(30) + 1) / (random(9) + 1);
    b = bal(p); r = vecmin(p);
    if([bal(k * p), vecmin(k * p)] != [mk(b[1], k * b[2]), k * r], ok = 0);
    if([bal([p[2], p[3], p[1]]), vecmin(p)] != [mk(rot[b[1]], b[2]), r], ok = 0));
  chk(ok, "I: scaling by positive rationals and rotating the rays act on (Balance, i*radius)");
}
i_checks();

\\ ---------------------------------------------------------------- K's sign level and the turn
g = ffgen(2^2, 'g);
f4check() = chk(g^3 == 1 && g != 1 && -g^0 == g^0 && g^0 + g != 0 && g^0 + g^2 != 0, "F4: turn^3 = 1, -1 = 1, and 1 never cancels the turn");
f4check();

print("\nall good.");
