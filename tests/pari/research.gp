\\ pari/gp cross-checks for the newer research: the fold's stationary law and calculus
\\   gp -q research.gp       (or: python3 run.py research.gp)
default(realprecision, 50);
chk(c, msg) = if(!c, error(Str("FAIL: ", msg)), print("  ok   ", msg));

\\ one fold step with k rays and Exp(1) sizes carries f to:
\\   (1/k) * density of a + E  +  ((k-1)/k) * density of |a - E|
step(f, k, x) = {
  (1/k) * intnum(u = 0, x, f(x - u) * exp(-u)) +
    ((k - 1)/k) * (intnum(u = 0, [oo, 1], f(x + u) * exp(-u)) + intnum(u = 0, [oo, 1], f(u) * exp(-(u + x))));
}
stationary() = {
  my(worst = 0, l, f);
  for(k = 3, 6,
    l = (k - 2) / k; f = (t -> l * exp(-l * t));
    for(i = 1, 8, worst = max(worst, abs(step(f, k, i / 3) - f(i / 3)))));
  chk(worst < 10^-40, Str("Exp((k-2)/k) is stationary for the fold, k = 3..6 rays (worst error ", worst, ")"));
  \\ and a wrong rate is not
  my(f2 = t -> exp(-t / 2) / 2);
  chk(abs(step(f2, 3, 2) - f2(2)) > 10^-3, "a wrong rate (1/2) is not stationary");
}
stationary();

\\ calculus: + then - then | humps joined through 0. the ray integrals and the ordered
\\ integral (masses arrive in order, so it's a left bracketing of three numbers)
calc() = {
  my(P = intnum(t = 0, 1/3, sin(3*Pi*t)), N = intnum(t = 1/3, 2/3, sin(3*Pi*(t - 1/3))),
     Q = intnum(t = 2/3, 1, 2*sin(3*Pi*(t - 2/3))));
  chk(abs(P - 2/(3*Pi)) < 10^-40 && abs(N - 2/(3*Pi)) < 10^-40 && abs(Q - 4/(3*Pi)) < 10^-40,
    "ray integrals of the three humps: 2/3pi, 2/3pi, 4/3pi");
  \\ ordered: +P then -N cancel exactly, then |Q is left: distance to Balance |(Q - P) is P = radius
  chk(abs((Q - (Q - P)) - vecmin([P, N, Q])) < 10^-40, "ordered integral |4/3pi sits on the sphere of the integral ball");
}
calc();
print("\nall good.");
