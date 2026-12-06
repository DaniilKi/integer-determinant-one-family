"""Task A(i): independent exact rebuild of the degree-62 bitangent witness.

Claim under test (BITANGENT_SPLIT.md, section 2):
  d = 62, base field k = F_14957[a]/(a^2+3639), slice r = 1,
  original output (P,Q,r) = (14370, 4265a, 1), normalized target (L,M) = (7704a, 8980),
  contacts a and s*a with s = 10115, residual simple factors of degrees 19 and 39 over k,
  and (13,13,13,19) over the cubic extension of k.

Everything is exact arithmetic in F_p, F_{p^2}, F_{p^6} and k[x]/(g19) (a field with p^38 elements).
The forward map is the integer polynomial map of INTEGER_FIBRE_FAMILY.md with
  b=d-1, c=d-2, k=c*b^max(0,d-4), m=b*k, gamma=1/(c*k),
evaluated through its cleared form (valid where X != 0):
  t=1+mXY, A=1+kX(XZ-dY), P=(bA^c t^d-ct-t^2)/(cmX^2), Q=(dA^c t^(d-1)-2t-c)/(ckX), R=XA.
Prints PASS/FAIL, exits non-zero on failure.
"""
import sys
from math import gcd, lcm, isqrt
import flint

p, d = 14957, 62
S_RATIO = 10115
checks = []


def ok(name, cond):
    checks.append((name, bool(cond)))
    print(("ok   " if cond else "FAIL ") + name)


def prime_divisors(n):
    out, t = [], 2
    while t * t <= n:
        if n % t == 0:
            out.append(t)
            while n % t == 0:
                n //= t
        t += 1
    if n > 1:
        out.append(n)
    return out


# ---------- prime field data ----------
ok("p = 14957 is prime", all(p % t for t in range(2, isqrt(p) + 1)))
ok("p is good: p does not divide d(d-1)(d-2)", gcd(p, d * (d - 1) * (d - 2)) == 1)
s = S_RATIO
Qs = ((d - 2) * pow(s, d, p) - d * pow(s, d - 1, p) + d * s - (d - 2)) % p
dQs = ((d - 2) * d * pow(s, d - 1, p) - d * (d - 1) * pow(s, d - 2, p) + d) % p
ok("Q(s)=0 mod p at s=10115", Qs == 0)
ok("s is a simple root of Q and s not in {1,-1}", dQs != 0 and s not in (1, p - 1))
A = d * (pow(s, d - 1, p) - 1) * pow(2 * (s - 1), -1, p) % p
ok("A = d(s^(d-1)-1)/(2(s-1)) = 11933", A == 11933)
a2 = (-3639) % p
ok("-3639 is a non-square mod p (a^2+3639 irreducible)", pow(a2, (p - 1) // 2, p) == p - 1)
a60 = pow(a2, 30, p)
ok("a^60 = 8809 and A*a^60 = 1", a60 == 8809 and A * a60 % p == 1)
Lc = (d * a60 - 2) % p          # L = Lc * a
M0 = a2 * ((d - 1) * a60 - 1) % p
ok("(L,M) = (7704 a, 8980) from L=d a^(d-1)-2a, M=(d-1)a^d-a^2", (Lc, M0) == (7704, 8980))

# ---------- the quadratic field k ----------
Fp = flint.fmpz_mod_poly_ctx(p)
kctx = flint.fq_default_ctx(p, 2, var="a", modulus=Fp([3639, 0, 1]))
a = kctx.gen()
ok("a^2 = -3639 in k", a * a == kctx(a2))
R = flint.fq_default_poly_ctx(kctx)
w = R.gen()
L, M = kctx(Lc) * a, kctx(M0)
F = w ** d - w ** 2 - L * w + M
dF = F.derivative()
sa = kctx(s) * a
ok("F(a)=F'(a)=0 and F(sa)=F'(sa)=0 (two tangencies)",
   F(a) == 0 and dF(a) == 0 and F(sa) == 0 and dF(sa) == 0)
contacts = (w - a) ** 2 * (w - sa) ** 2
B, rem = divmod(F, contacts)
ok("F = (w-a)^2 (w-sa)^2 * B exactly, deg B = 58", rem == 0 and B.degree() == 58)
ok("B(a) != 0 and B(sa) != 0 (contacts have multiplicity exactly two)", B(a) != 0 and B(sa) != 0)
ok("B is squarefree", B.gcd(B.derivative()).degree() == 0)
ok("gcd(F,F') = (w-a)(w-sa)", F.gcd(dF) == (w - a) * (w - sa))


def frobenius_irreducible(g, q):
    """Rabin test over a field with q elements, with Frobenius iterated by q-th powers."""
    n = g.degree()
    xg = w % g
    powers = {0: xg}
    h = xg
    for i in range(1, n + 1):
        h = h.pow_mod(q, g)
        powers[i] = h
    if powers[n] != xg:
        return False
    for ell in prime_divisors(n):
        if g.gcd(powers[n // ell] - xg).degree() != 0:
            return False
    return True


lead, fac = B.factor()
degs = sorted(g.degree() for g, e in fac)
ok("B over k: irreducible factors of degrees 19 and 39, each once", degs == [19, 39] and all(e == 1 for g, e in fac))
ok("both factors pass an independent Rabin/Frobenius irreducibility test over k (q = p^2)",
   all(frobenius_irreducible(g, p * p) for g, e in fac))
prod = contacts
for g, e in fac:
    prod = prod * g
ok("product of contacts and the two factors rebuilds F", prod * lead == F)

# cross-check with the scaled polynomial over the prime field: F(a y) = a^d * Fs(y)
y = flint.nmod_poly([0, 1], p)
Fs = y ** d - A * y ** 2 - (d - 2 * A) * y + (d - 1 - A)
Bs, rems = divmod(Fs, (y - 1) ** 2 * (y - s) ** 2)
_, facs = Bs.factor()
ok("scaled B_s over F_p: degrees 19 and 39", rems == 0 and sorted(g.degree() for g, e in facs) == [19, 39])
scaled_ok = True
ad = a ** d
for j in range(d + 1):
    cF = F.coeffs()[j] if j < len(F.coeffs()) else kctx(0)
    if cF * a ** j != ad * kctx(int(Fs[j])):   # coefficient of y^j in F(a y)
        scaled_ok = False
ok("F(a y) = a^d F_s(y) coefficientwise (physical and scaled polynomials agree)", scaled_ok)

# ---------- original output coordinates ----------
b, c = d - 1, d - 2
kpar = c * pow(b, max(0, d - 4), p) % p
m = b * kpar % p
gamma = pow(c * kpar, -1, p)
Pout = gamma * M0 * pow(b, -1, p) % p
Qout_c = gamma * Lc % p
ok("original output (P,Q,r) = (14370, 4265 a, 1) from L=rQ/gamma, M=r^2 b P/gamma",
   (Pout, Qout_c) == (14370, 4265))

# ---------- forward map at an actual source point over k[x]/(g19) ----------
g19 = [g for g, e in fac if g.degree() == 19][0]


class Ext:
    """Element of k[x]/(g19), a field with p^38 elements."""
    __slots__ = ("v",)

    def __init__(self, v):
        self.v = v % g19

    @staticmethod
    def const(c0):
        return Ext(R([kctx(c0) if not isinstance(c0, flint.fq_default) else c0]))

    def __add__(self, o): return Ext(self.v + o.v)
    def __sub__(self, o): return Ext(self.v - o.v)
    def __mul__(self, o): return Ext(self.v.mul_mod(o.v, g19))
    def __eq__(self, o): return (self.v - o.v) % g19 == 0
    def inv(self): return Ext(self.v.inverse_mod(g19))

    def __pow__(self, e):
        return Ext(self.v.pow_mod(e, g19))


C = Ext.const
root = Ext(w)                          # a root of the degree-19 simple factor
ok("F(root) = 0 in k[x]/(g19)", (root ** d - root ** 2 - C(L) * root + C(M)) == C(0))
# inverse reconstruction (INTEGER_FIBRE_FAMILY section 3, r = 1): v = w
pt, qt, rt = C(Pout), C(kctx(Qout_c) * a), C(1)
v = root
gam = C(gamma)
ginv = C(pow(gamma, -1, p))
hprime = C(d) * v ** (d - 1) - C(2) * v - qt * ginv           # h'(v), r = 1
U_ = gam * C(pow(b, -1, p)) * hprime
X = (C(m) * U_).inv()
Y = (v - X.inv()) * C(pow(m, -1, p))
Z = (rt - X + C(d * kpar % p) * X * X * Y) * (C(kpar) * X * X * X).inv()
# forward polynomial map, cleared form
t = C(1) + C(m) * X * Y
Aq = C(1) + C(kpar) * X * (X * Z - C(d) * Y)
Pf = (C(b) * Aq ** c * t ** d - C(c) * t - t * t) * (C(c * m % p) * X * X).inv()
Qf = (C(d) * Aq ** c * t ** (d - 1) - C(2) * t - C(c)) * (C(c * kpar % p) * X).inv()
Rf = X * Aq
ok("forward map at the reconstructed point gives (P,Q,R) = (14370, 4265a, 1)",
   Pf == pt and Qf == qt and Rf == rt)
ok("the source coordinate X is not in k (the point lives in degree 19 over k, not in k)",
   X.v.degree() >= 1)
# the 19 Frobenius conjugates are 19 distinct source points: root has exact degree 19 over k
ok("root has exact degree 19 over k", frobenius_irreducible(g19, p * p))

# ---------- cubic extension of k ----------
k6 = flint.fq_default_ctx(p, 6, var="z")
R6 = flint.fq_default_poly_ctx(k6)
x6 = R6.gen()
alphas = (x6 * x6 + k6(3639)).roots()
alpha = alphas[0][0]
ok("x^2+3639 has a root alpha in F_{p^6}", len(alphas) == 2 and alpha * alpha == k6(a2))
F6 = x6 ** d - x6 ** 2 - k6(Lc) * alpha * x6 + k6(M0)
_, fac6 = F6.factor()
simple6 = sorted(g.degree() for g, e in fac6 if e == 1)
double6 = sorted(g.degree() for g, e in fac6 if e == 2)
ok("over F_{p^6}: simple factor degrees (13,13,13,19), two double linear contacts",
   simple6 == [13, 13, 13, 19] and double6 == [1, 1] and len(fac6) == 6)

# ---------- consequence for exponents ----------
E = lcm(*range(1, d + 1)) // (13 * 19)
ok("E = lcm(1..62)/(13*19) is divisible by neither 19 nor 39", E % 19 != 0 and E % 39 != 0)
reach = [True] + [False] * d
for part in range(2, d + 1):
    if E % part:
        for n in range(part, d + 1):
            reach[n] = reach[n] or reach[n - part]
ok("partition model for E: among sizes 62,60,59,58 only 58 has a failing partition",
   [n for n in (62, 60, 59, 58) if reach[n]] == [58])
ok("58 = 13+13+13+19", 3 * 13 + 19 == 58)

bad = [n for n, c0 in checks if not c0]
print(f"parameters: d={d}, p={p}, k=F_p[a]/(a^2+3639), s={s}, A={A}, (L,M)=({Lc}a,{M0}), (P,Q,r)=({Pout},{Qout_c}a,1)")
if bad:
    print("FAIL:", bad)
    sys.exit(1)
print(f"PASS ({len(checks)} checks)")
