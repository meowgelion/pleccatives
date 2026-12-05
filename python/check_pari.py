"""
independent checks with pari/gp (number theory system), via cypari2.
    pip install cypari2 && python3 check_pari.py
"""
import cypari2
gp = cypari2.Pari()
gp.set_real_precision(60)
ok = lambda m: print("  ok  ", m)
q = lambda s: gp(s)

# --- eisenstein integers: Z[w], w^2 + w + 1 = 0
red = lambda e: q(f"lift(Mod({e}, x^2+x+1))")
assert red("(3+x)*(3+x^2)") == 7 and red("(4+x)*(4+x^2)") == 13
assert red("(5+2*x)*(5+2*x^2)") == 19 and red("-x^2*(1-x)^2") == 3
ok("factorizations 7, 13, 19, 3 = −ω²(1−ω)² in ℤ[ω]")
nf = q("nf = nfinit(x^2+x+1)")
assert int(q("#idealfactor(nf, 7)[,1]")) == 2 and q("idealfactor(nf, 3)[1,2]") == 2 \
       and int(q("#idealfactor(nf, 2)[,1]")) == 1
ok("7 splits, 3 ramifies, 2 stays prime (as it should for primes ≡ 1, 0, 2 mod 3)")
assert q("nfeltnorm(nf, 5 + 2*x)") == 25 - 10 + 4
ok("norm(a + bω) = a² − ab + b²")
bnf = q("bnf = bnfinit(x^2+x+1)")
assert int(q("bnf.tu[1]")) == 6 and int(q("#bnf.fu")) == 0
ok("unit group of ℤ[ω] is exactly the 6 roots of unity (±1, ±ω, ±ω²)")

# --- circulant / group ring Q[C3] = Q[x]/(x^3 - 1) = Q × Q(ω)
assert str(q("factor(x^3-1)[,1]")) == "[x - 1, x^2 + x + 1]~"
ok("x³ − 1 = (x − 1)(x² + x + 1): the ring splits as mass × plane")
f = q("factor(a^3+b^3+c^3-3*a*b*c)")
assert int(q("#factor(a^3+b^3+c^3-3*a*b*c)[,1]")) == 2
assert q("(a^3+b^3+c^3-3*a*b*c) - (a+b+c)*(a^2+b^2+c^2-a*b-b*c-c*a)") == 0
ok("det = a³+b³+c³−3abc = (a+b+c)(a²+b²+c²−ab−bc−ca)")

# --- dynamics threshold
R = q("polresultant((m^2-r)^2+r-m, deriv((m^2-r)^2+r-m, m), m)")
assert q(f"({R}) - (256*r^4-288*r^2-27)") == 0
rstar = q("sqrt(9+6*sqrt(3))/4")
assert str(q(f"algdep({rstar}, 4)")) == "256*x^4 - 288*x^2 - 27"
assert abs(float(q("polrootsreal(256*x^4-288*x^2-27)[2]")) - float(rstar)) < 1e-40
ok("threshold √(9+6√3)/4: resultant and algdep both give 256r⁴ − 288r² − 27")

# --- the exponentials
w = q("w = exp(2*Pi*I/3)")
assert abs(complex(q("2^w")) - complex(0.583487370, 0.399427699)) < 1e-8
assert q("abs(w^w + exp(-Pi/sqrt(3))*w)") < q("1e-50")
coef = [q(f"suminf(k=0, log(2)^(3*k+{j})/(3*k+{j})!)") for j in range(3)]
assert q(f"abs({coef[0]} + {coef[1]}*w + {coef[2]}*w^2 - 2^w)") < q("1e-50")
assert q(f"abs({coef[0]}^3+{coef[1]}^3+{coef[2]}^3-3*{coef[0]}*{coef[1]}*{coef[2]} - 1)") < q("1e-50")
ok("2^ω, ω^ω, the matrix coefficients of 2^(|1) and det = 1, to 50 digits")

# --- which numbers of signs fit in bits: ord_n(2) must divide the width
fits = {n: int(q(f"znorder(Mod(2,{n}))")) for n in (3, 5, 7, 9, 15, 17, 31)}
print("        order of 2 mod n:", fits)
for n, o in fits.items():
    for b in (8, 16, 32, 64, 128):
        assert ((2**b - 1) % n == 0) == (b % o == 0)
ok("n signs fit b bits exactly ⟺ the order of 2 mod n divides b")
# --- which primes are "neutral currents" of a two-ray pile: p = a² − ab + b²
reps = {int(p) for p in q("primes([2,400])") if any(a*a - a*b + b*b == int(p) for a in range(40) for b in range(40))}
want = {int(p) for p in q("primes([2,400])") if int(p) == 3 or int(p) % 3 == 1}
assert reps == want
assert all(int(q(f"#idealfactor(nf, {p})[,1]")) == (2 if p % 3 == 1 else 1) for p in [int(t) for t in q("primes([2,400])")] if p != 3)
ok("a prime is a² − ab + b² (the plane norm of a pile on two rays) ⟺ p = 3 or p ≡ 1 mod 3")
print("\nall good.")
