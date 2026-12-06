"""Exact checks for RATE_LIMITS sections 3-4 (cusp residual, 5/16 construction).

F(w) = w^d - w^2 - L w + M.  Cusp at a:  a^(d-2) = 2/(d(d-1)),  L = d a^(d-1) - 2a,  M = (d-1) a^d - a^2.
C_d(y) = [y^d - 1 - d(y-1) - binom(d,2)(y-1)^2]/(y-1)^3,  n = d-3.

 1  integer identities for C_d (all even d in [6,200]); Taylor form; coefficients binom(j+2,2)
 2  d = p+1: C(1+z) = z^(n-1)(z+1) mod p and v_p(constant) = 1 (all primes 5 <= p < 400)
 3  no integer root of C_d for even d in [12,200]: sign check on [-300,300] and the inequality 2^(d-2) > (9/8)d^2
 4  w F' - d F = (d-2)w^2 + (d-1)L w - dM, equal to (d-2)(w-a)^2 at a cusp   (finite fields, several d and primes)
 5  d = 18: the two finite-field cusp targets quoted in RATE_LIMITS, refactored independently
 6  d = 18: cycle types of C_18 mod l seen for good l < 6000 (must include [14,1], an odd permutation)
 7  the 5/16 exponent is admissible in the partition model, even d coprime to 3, 20 <= d <= 400
 8  the bound 1/4 for the cut-off-d/4 exponent fails only through three-prime sums of d-3 (same range), as claimed

All arithmetic exact (Python ints, python-flint nmod_poly).  Prints PASS/FAIL; exit code 1 on failure.
"""
import sys
from math import comb, gcd, log
from flint import nmod_poly, fmpz_poly

FAILS = []


def report(name, ok, detail=""):
    print(f"[{'ok' if ok else 'FAIL'}] {name} {detail}")
    if not ok:
        FAILS.append(name)


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def C_coeffs(d):
    """coefficients of C_d, low degree first: coefficient of y^(d-3-j) is binom(j+2,2)."""
    return [comb(j + 2, 2) for j in range(d - 3, -1, -1)]


def numerator(d):
    """y^d - 1 - d(y-1) - binom(d,2)(y-1)^2, low degree first."""
    c = [0] * (d + 1)
    c[d] = 1
    b = comb(d, 2)
    c[0] += -1 + d - b
    c[1] += -d + 2 * b
    c[2] += -b
    return c


def check1():
    ok = True
    for d in range(6, 201, 2):
        C = fmpz_poly(C_coeffs(d))
        ok &= C * fmpz_poly([-1, 1]) ** 3 == fmpz_poly(numerator(d))
        # Taylor form: C(1+z) = sum_{j=3}^d binom(d,j) z^(j-3)
        shifted = C(fmpz_poly([1, 1]))
        ok &= shifted == fmpz_poly([comb(d, j) for j in range(3, d + 1)])
    report("1 C_d identities, even d in [6,200]", ok)


def check2():
    ok = True
    cnt = 0
    for p in primes_upto(400):
        if p < 5:
            continue
        d, n = p + 1, p - 2
        tay = [comb(d, j) for j in range(3, d + 1)]
        red = [c % p for c in tay]
        expect = [0] * (n - 1) + [1, 1]
        ok &= red == expect
        ok &= tay[0] % p == 0 and tay[0] % (p * p) != 0
        cnt += 1
    report("2 d=p+1: C(1+z) = z^(n-1)(z+1) mod p, constant term has p-valuation 1", ok, f"{cnt} primes 5<=p<400")


def check3():
    ok = True
    for d in range(12, 201, 2):
        C = fmpz_poly(C_coeffs(d))
        ok &= all(int(C(t)) != 0 for t in range(-300, 301))
        ok &= 2 ** (d - 2) * 8 > 9 * d * d
        num = fmpz_poly(numerator(d))
        ok &= int(num(-1)) == 2 * d * (2 - d)
    report("3 no integer root of C_d in [-300,300]; 2^(d-2) > (9/8)d^2; numerator(-1) = 2d(2-d)", ok, "even d in [12,200]")


def cusp_data(d, l):
    """all a in F_l with a^(d-2) = 2/(d(d-1)); returns list of (a,L,M)."""
    if (d * (d - 1) * (d - 2)) % l == 0 or l == 2:
        return []
    rhs = 2 * pow(d * (d - 1), -1, l) % l
    out = []
    for a in range(1, l):
        if pow(a, d - 2, l) == rhs:
            L = (d * pow(a, d - 1, l) - 2 * a) % l
            M = ((d - 1) * pow(a, d, l) - a * a) % l
            out.append((a, L, M))
    return out


def Fpoly(d, L, M, l):
    c = [0] * (d + 1)
    c[d] = 1
    c[2] = -1 % l
    c[1] = -L % l
    c[0] = M % l
    return nmod_poly(c, l)


def check4():
    ok = True
    cnt = 0
    for d in (8, 10, 14, 18, 20, 26):
        for l in primes_upto(400):
            # identity for random (L,M)
            if l > 3 and (d * (d - 1) * (d - 2)) % l:
                for (L, M) in ((1, 2), (5, 7), (l - 3, 11)):
                    F = Fpoly(d, L, M, l)
                    w = nmod_poly([0, 1], l)
                    lhs = w * F.derivative() - d * F
                    ok &= lhs == nmod_poly([(-d * M) % l, ((d - 1) * L) % l, (d - 2) % l], l)
                for (a, L, M) in cusp_data(d, l):
                    F = Fpoly(d, L, M, l)
                    w = nmod_poly([0, 1], l)
                    lin = nmod_poly([-a % l, 1], l)
                    ok &= w * F.derivative() - d * F == (d - 2) * lin * lin
                    q, r = divmod(F, lin ** 3)
                    ok &= r == 0 and q(a) != 0                      # exactly triple
                    ok &= gcd_deg(q, q.derivative()) == 0           # residual separable
                    # residual equals a^n C_d(w/a)
                    n = d - 3
                    Cc = C_coeffs(d)
                    scaled = nmod_poly([Cc[i] * pow(a, n - i, l) % l for i in range(n + 1)], l)
                    ok &= scaled == q
                    cnt += 1
    report("4 wF'-dF identity; at a cusp it is (d-2)(w-a)^2; triple root exact; residual = a^n C_d(w/a), separable", ok, f"{cnt} cusp targets")


def gcd_deg(f, g):
    return f.gcd(g).degree()


def factor_type(poly):
    c, fac = poly.factor()
    t = []
    for g, e in fac:
        t += [g.degree()] * e
    return sorted(t)


def check5():
    d = 18
    ok = True
    for l, L, M, want in ((971, 718, 418, [3, 5, 7]), (47387, 13104, 44408, [5, 5, 5]), (59, 49, 46, [15])):
        F = Fpoly(d, L, M, l)
        c, fac = F.factor()
        triple = [g for g, e in fac if e == 3 and g.degree() == 1]
        simple = sorted(g.degree() for g, e in fac if e == 1)
        good = (l not in (2, 17)) and ((d - 1) * (d - 2)) % l != 0
        ok &= good and len(triple) == 1 and simple == want and sum(simple) == 15
        a = (-int(triple[0][0])) % l
        ok &= pow(a, d - 2, l) == 2 * pow(d * (d - 1), -1, l) % l
        ok &= factor_type(nmod_poly(C_coeffs(d), l)) == want
    report("5 d=18 cusp targets (971;718,418)->(3,5,7), (47387;13104,44408)->(5,5,5), (59;49,46)->(15)", ok)


def check6():
    d, n = 18, 15
    types = {}
    for l in primes_upto(6000):
        if l == 2 or (d * (d - 1) * (d - 2)) % l == 0:
            continue
        C = nmod_poly(C_coeffs(d), l)
        if gcd_deg(C, C.derivative()) != 0:
            print("   C_18 not separable mod good prime", l)
            FAILS.append("6 separability")
            continue
        t = tuple(factor_type(C))
        types.setdefault(t, l)
    ok = (1, 14) in types and (3, 5, 7) in types
    odd = [t for t in types if (n - len(t)) % 2 == 1]
    ok &= len(odd) > 0
    report("6 d=18: C_18 separable at every good prime l<6000 (l not dividing 18*17*16); cycle types seen", ok,
           f"{len(types)} types; [1,14] at l={types.get((1,14))}, [3,5,7] at l={types.get((3,5,7))}, [5,5,5] at l={types.get((5,5,5))}")


def admissible_partition_model(E, sizes):
    """True iff every partition of every n in sizes has a part dividing E."""
    for n in sizes:
        bad = [h for h in range(1, n + 1) if E % h]
        reach = [False] * (n + 1)
        reach[0] = True
        for s in range(1, n + 1):
            reach[s] = any(h <= s and reach[s - h] for h in bad)
        if reach[n]:
            return False, n
    return True, None


def build_exponent(d, cut_small, cut_rep, P):
    """lcm of: integers <= cut_small, primes of the repeated class <= cut_rep, prime powers <= d,
    the four sizes, and one endpoint of each binary prime representation of a size."""
    from math import lcm
    sizes = [d, d - 2, d - 3, d - 4]
    E = 1
    for k in range(1, int(cut_small) + 1):
        E = lcm(E, k)
    rep = (d - 3) % 3
    for p in P:
        if p > d:
            break
        if p % 3 == rep and p <= cut_rep:
            E = lcm(E, p)
        q = p * p
        while q <= d:
            E = lcm(E, q)
            q *= p
    for n in sizes:
        E = lcm(E, n)
    pset = set(P)
    for n in sizes:
        for p in P:
            if 2 * p > n:
                break
            if (n - p) in pset and E % p and E % (n - p):
                E = lcm(E, p)
    return E, sizes


def check7_8():
    P = primes_upto(500)
    ok7 = ok8 = True
    worst = 0
    cnt = 0
    for d in range(20, 401, 2):
        if d % 3 == 0:
            continue
        E, sizes = build_exponent(d, d / 4, 3 * d / 8, P)
        adm, n = admissible_partition_model(E, sizes)
        ok7 &= adm
        cnt += 1
        # control: without the repeated-class primes above d/4 the only failures are three-prime sums of d-3
        E0, _ = build_exponent(d, d / 4, d / 4, P)
        for m in sizes:
            adm0, _ = admissible_partition_model(E0, [m])
            if not adm0:
                ok8 &= (m == d - 3)
                omitted = [p for p in P if p <= m and E0 % p]
                three = any((m - p - q) in omitted for p in omitted for q in omitted if m - p - q > 0)
                ok8 &= three
    report("7 5/16 exponent admissible in the partition model, even d coprime to 3, 20<=d<=400", ok7, f"{cnt} degrees")
    report("8 control: cut-off d/4 alone fails only at size d-3 and only through three omitted primes", ok8)


def main():
    print("cusp_and_constructions.py")
    check1()
    check2()
    check3()
    check4()
    check5()
    check6()
    check7_8()
    if FAILS:
        print("FAIL:", "; ".join(FAILS))
        sys.exit(1)
    print("PASS")


if __name__ == "__main__":
    main()
