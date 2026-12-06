"""Task B: exact replay of the local data of ALTERNATING_SUBSEQUENCE.md for d = 2p, primes 7 <= p <= 101.

For each p (d = 2p, N = 2p-4), with Q = (d-2)s^d - d s^(d-1) + d s - (d-2), U = Q/((s-1)^3 (s+1)),
T = 1+s+...+s^(d-2), A = pT, F(y) = y^d - A y^2 - (d-2A) y + d-1-A  (coefficients in Z[s]):

  (R1) U(1) = d(d-1)(d-2)/12 and U(-1) = d(d-2)/4 have p-adic valuation exactly one;
       U = -2 (s-1)^(p-3) (s+1)^(p-1) mod p; the leading coefficient of U is a p-unit.
  (R2) Eisenstein data of the two clusters: writing U(1+t) and U(-1+t), the reduction mod p is
       unit * t^(p-3) * (unit at t=0) resp. unit * t^(p-1) * (unit at t=0), constant term of valuation one.
       (Hensel + Eisenstein then give two totally ramified places with e = p-3 and e = p-1.)
  (R3) plus place (s = 1 mod P): the coefficients c_j(s) in Z[s] of F(-1+x) satisfy
       c_0 = p*c0', c0'(1) != 0 mod p;  c_j in p Z[s] for 1 <= j <= p-1;  c_p(1) != 0 mod p.
  (R4) minus place (s = -1 mod P): F(1+x) = x^2 G(x) identically in s; the coefficients g_i(s) satisfy
       g_0 = p*g0', g0'(-1) != 0 mod p;  g_i in p Z[s] for 1 <= i <= p-3;  g_(p-2)(-1) != 0 mod p.
  (R5) gcd(p, p-3) = 1 and gcd(p-2, p-1) = 1 (the Newton slopes 1/p and 1/(p-2) are not absorbed).
  (R6) U is irreducible over Q: (a) FLINT factorisation over Z; (b) independent certificate: a prime l,
       not dividing the leading coefficient, where U mod l is squarefree and no sub-multiset of its
       factor degrees sums to p-3 (the only split allowed by the p-adic factorisation is (p-3, p-1)).
  (R7) which p have an odd prime q dividing p-1 to odd order (discriminant test gives S_N), which do not.

Also (R8): FLINT irreducibility of U for all primes 103 <= p <= PMAX_EXTRA (evidence beyond the brief).
Exact arithmetic only.  Prints PASS/FAIL, exits non-zero on failure.
"""
import sys
from math import comb, gcd, isqrt
from flint import fmpz_poly, nmod_poly

PMAX = 101
PMAX_EXTRA = 199
checks_failed = []


def primes_upto(n):
    return [t for t in range(2, n + 1) if all(t % r for r in range(2, isqrt(t) + 1))]


def vp(n, p):
    n = abs(int(n))
    assert n != 0
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def build(p):
    d = 2 * p
    s = fmpz_poly([0, 1])
    Q = (d - 2) * s ** d - d * s ** (d - 1) + d * s - (d - 2)
    U, rem = divmod(Q, (s - 1) ** 3 * (s + 1))
    assert rem == 0
    return d, s, Q, U


def taylor_shift(coeffs, c):
    """coefficients of f(c+t) from those of f, exact integers."""
    sh = [int(v) for v in coeffs]
    n = len(sh) - 1
    for i in range(n):
        for j in range(n - 1, i - 1, -1):
            sh[j] += c * sh[j + 1]
    return sh


def shifted_F(d, p, s, c):
    """Coefficients (list of fmpz_poly in s) of F(c + x), computed by honest expansion."""
    one = fmpz_poly([1])
    T = sum((s ** j for j in range(d - 1)), fmpz_poly([0]))
    A = p * T
    # (c+x)^k as integer coefficient lists
    def pw(k):
        return [comb(k, j) * c ** (k - j) for j in range(k + 1)]
    out = [fmpz_poly([0]) for _ in range(d + 1)]
    for j, v in enumerate(pw(d)):
        out[j] += v * one
    for j, v in enumerate(pw(2)):
        out[j] += -v * A
    for j, v in enumerate(pw(1)):
        out[j] += -v * (d * one - 2 * A)
    out[0] += (d - 1) * one - A
    return out, T, A


def all_div(poly, p):
    return all(int(v) % p == 0 for v in poly.coeffs())


def subset_sums(degs):
    r = {0}
    for g in degs:
        r |= {x + g for x in r}
    return r


def irreducibility_certificate(U, p):
    lc = int(U[U.degree()])
    for l in primes_upto(4000):
        if lc % l == 0 or l == p:
            continue
        Ul = nmod_poly([int(v) % l for v in U.coeffs()], l)
        if Ul.gcd(Ul.derivative()).degree() != 0:
            continue
        _, fac = Ul.factor()
        degs = [g.degree() for g, e in fac for _ in range(e)]
        if (p - 3) not in subset_sums(degs):
            return l, sorted(degs)
    return None


def check_prime(p):
    d, s, Q, U = build(p)
    N = d - 4
    res = {}
    # R1
    u1, um1 = int(U(1)), int(U(-1))
    res["R1 values"] = (u1 == d * (d - 1) * (d - 2) // 12 and um1 == d * (d - 2) // 4
                        and vp(u1, p) == 1 and vp(um1, p) == 1)
    y = nmod_poly([0, 1], p)
    res["R1 reduction"] = (nmod_poly([int(v) % p for v in U.coeffs()], p) == -2 * (y - 1) ** (p - 3) * (y + 1) ** (p - 1)
                           and int(U[N]) % p != 0 and U.degree() == N)
    # R2
    sh_plus = taylor_shift(U.coeffs(), 1)
    sh_minus = taylor_shift(U.coeffs(), -1)
    # mod p: U(1+t) = -2 t^(p-3) (t+2)^(p-1); lowest nonzero coefficient index p-3, value -2*2^(p-1) unit
    res["R2 plus cluster"] = (all(v % p == 0 for v in sh_plus[:p - 3]) and sh_plus[p - 3] % p != 0 and vp(sh_plus[0], p) == 1)
    res["R2 minus cluster"] = (all(v % p == 0 for v in sh_minus[:p - 1]) and sh_minus[p - 1] % p != 0 and vp(sh_minus[0], p) == 1)
    # R3 plus place: s -> 1
    cF, T, A = shifted_F(d, p, s, -1)
    c0 = cF[0]
    c0p = fmpz_poly([int(v) // p for v in c0.coeffs()])
    res["R3 plus place"] = (int(T(1)) % p == p - 1 and all_div(c0, p) and int(c0p(1)) % p != 0
                            and all(all_div(cF[j], p) for j in range(1, p))
                            and int(cF[p](1)) % p != 0)
    # R4 minus place: s -> -1
    cG, T, A = shifted_F(d, p, s, 1)
    g = cG[2:]
    g0p = fmpz_poly([int(v) // p for v in g[0].coeffs()])
    res["R4 minus place"] = (cG[0] == 0 and cG[1] == 0 and int(T(-1)) % p == 1
                             and all_div(g[0], p) and int(g0p(-1)) % p != 0
                             and all(all_div(g[i], p) for i in range(1, p - 2))
                             and int(g[p - 2](-1)) % p != 0)
    # R5
    res["R5 coprimality"] = gcd(p, p - 3) == 1 and gcd(p - 2, p - 1) == 1 and p - 4 >= 3
    # R6
    _, fz = U.factor()
    res["R6a flint irreducible"] = len(fz) == 1 and fz[0][1] == 1
    cert = irreducibility_certificate(U, p)
    res["R6b mod-l certificate"] = cert is not None
    # R7
    odd_q = [q for q in primes_upto(p) if q > 2 and (p - 1) % q == 0 and vp(p - 1, q) % 2 == 1]
    for name, val in res.items():
        if not val:
            checks_failed.append((p, name))
    status = "ok  " if all(res.values()) else "FAIL"
    print(f"{status} p={p:3d} d={d:3d} N={N:3d} U irreducible; certificate l={cert[0] if cert else None}; "
          f"odd q || p-1 to odd order: {odd_q if odd_q else 'none (p-1 = 2^a b^2)'}")
    return bool(odd_q)


if __name__ == "__main__":
    ps = [p for p in primes_upto(PMAX) if p >= 7]
    with_q = [p for p in ps if check_prime(p)]
    without_q = [p for p in ps if p not in with_q]
    print(f"primes tested: {len(ps)} (7..{PMAX}); discriminant parity test applies to {len(with_q)}; "
          f"not to {without_q}")
    extra_bad = []
    extra = [p for p in primes_upto(PMAX_EXTRA) if p > PMAX]
    for p in extra:
        d, s, Q, U = build(p)
        _, fz = U.factor()
        if not (len(fz) == 1 and fz[0][1] == 1):
            extra_bad.append(p)
    print(f"R8: FLINT irreducibility of U for the {len(extra)} primes {PMAX} < p <= {PMAX_EXTRA}: "
          f"{'all irreducible' if not extra_bad else 'REDUCIBLE at ' + str(extra_bad)}")
    if checks_failed or extra_bad:
        print("FAIL:", checks_failed, extra_bad)
        sys.exit(1)
    print(f"PASS (R1-R7 for {len(ps)} primes 7..{PMAX}; R8 for {len(extra)} further primes)")
