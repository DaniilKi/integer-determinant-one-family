"""Task B: discriminant formula, swap identity and small-degree Galois certificates.

(D1) For even d in DEGREES, every good prime l <= LMAX and every root s of U mod l (s != 0, 1, -1):
       F_s has double roots at 1 and s; with c = (d-2)A, N = d-4:
       B(0) = -c/(d s), B(1) = c/(2(1-s)), B(s) = c/(2 s (s-1)),
       disc(B) = (-1)^(N(N-1)/2) * 4 d s^2 (s-1)^2 c^(N-3)   (computed independently as a resultant),
       s^(-d) F_s(s y) = F_(1/s)(y),
       and sign of Frobenius on the roots of B = Legendre symbol of disc(B)  (Stickelberger sanity check).
(D2) For d = 2p, p in SMALL_P: over all good primes l <= LGAL and all simple roots s of U mod l with
     squarefree B_s, collect the factor-degree types of B_s.  Since U is irreducible over Q
     (b1_twice_prime_local.py), all these are cycle types in the single group G = Gal(B_s / Q(s)).
     Certificate of A_N <= G independent of the local argument:
       an N-cycle (transitive), and a type with a part equal to p (its power is a p-cycle, p > N/2 gives
       primitivity, p <= N-3 gives Jordan).  An odd type then gives G = S_N.
     For p with p-1 = 2^a b^2 (17, 19) the script reports whether odd types occur.
(D3) For the remaining p <= 101 with p-1 = 2^a b^2 (37, 73, 101) the script searches one odd cycle type
     of B_s (one good prime l and one simple root s).  Together with A_N <= G (hand theorem) this
     gives G = S_N for these p as well.  It also records the plus-place parity criterion found in
     this audit: the square class of disc(B) is -(p-1)T, whose residue at the plus place is -1, so
     the discriminant is a non-square there whenever p = 3 mod 4.
Exact arithmetic only.  Prints PASS/FAIL, exits non-zero on failure.
"""
import sys
from math import gcd, isqrt
from flint import nmod_poly

DEGREES = (14, 16, 20, 22, 26, 34, 38, 46, 58, 62)
LMAX = 199
SMALL_P = (7, 11, 13, 17, 19)
LGAL = 1500
fails = []


def primes_upto(n):
    return [t for t in range(2, n + 1) if all(t % r for r in range(2, isqrt(t) + 1))]


def data(d, l, s):
    y = nmod_poly([0, 1], l)
    A = d * (pow(s, d - 1, l) - 1) * pow(2 * (s - 1), -1, l) % l
    F = y ** d - A * y ** 2 - (d - 2 * A) * y + (d - 1 - A)
    B, rem = divmod(F, (y - 1) ** 2 * (y - s) ** 2)
    return y, A, F, B, rem


def roots_of_U(d, l):
    out = []
    for s in range(2, l - 1):
        if ((d - 2) * pow(s, d, l) - d * pow(s, d - 1, l) + d * s - (d - 2)) % l == 0:
            out.append(s)
    return out


def d1():
    count = 0
    for d in DEGREES:
        N = d - 4
        for l in primes_upto(LMAX):
            if (d * (d - 1) * (d - 2)) % l == 0 or l == 2:
                continue
            for s in roots_of_U(d, l):
                y, A, F, B, rem = data(d, l, s)
                c = (d - 2) * A % l
                inv = lambda v: pow(v % l, -1, l)
                good = rem == 0 and c != 0
                good &= int(B(0)) == (-c * inv(d * s)) % l
                good &= int(B(1)) == (c * inv(2 * (1 - s))) % l
                good &= int(B(s)) == (c * inv(2 * s * (s - 1))) % l
                pred = ((-1) ** (N * (N - 1) // 2) * 4 * d * s * s * (s - 1) ** 2 * pow(c, N - 3, l)) % l
                # independent discriminant: (-1)^(N(N-1)/2) Res(B, B') for monic B
                disc = ((-1) ** (N * (N - 1) // 2) * int(B.resultant(B.derivative()))) % l
                good &= disc == pred and pred != 0
                # swap identity
                si = inv(s)
                y2, A2, F2, B2, rem2 = data(d, l, si)
                lhs = F(nmod_poly([0, s], l)) * inv(pow(s, d, l))
                good &= rem2 == 0 and lhs == F2
                # Stickelberger: sign of Frobenius = Legendre(disc)
                _, fac = B.factor()
                sign = (-1) ** (N - sum(e for g, e in fac))
                leg = 1 if pow(disc, (l - 1) // 2, l) == 1 else -1
                good &= sign == leg
                if not good:
                    fails.append(("D1", d, l, s))
                count += 1
    print(f"D1: discriminant formula, B(0), B(1), B(s), swap identity and parity checked at {count} (d, l, s)")
    return count


def d2():
    for p in SMALL_P:
        d, N = 2 * p, 2 * p - 4
        types = {}
        for l in primes_upto(LGAL):
            if (d * (d - 1) * (d - 2)) % l == 0 or l == 2:
                continue
            for s in roots_of_U(d, l):
                # simple root of U <=> simple root of Q (s != +-1)
                dq = ((d - 2) * d * pow(s, d - 1, l) - d * (d - 1) * pow(s, d - 2, l) + d) % l
                if dq == 0:
                    continue
                y, A, F, B, rem = data(d, l, s)
                if rem != 0 or B.gcd(B.derivative()).degree() != 0:
                    continue
                _, fac = B.factor()
                t = tuple(sorted(g.degree() for g, e in fac))
                types.setdefault(t, (l, s))
        ncycle = types.get((N,))
        pcyc = next(((t, w) for t, w in types.items() if p in t), None)
        odd = next(((t, w) for t, w in types.items() if (N - len(t)) % 2 == 1), None)
        has_alt = ncycle is not None and pcyc is not None and p > N // 2 and p <= N - 3
        if not has_alt:
            fails.append(("D2", p))
        expect_odd = any(q > 2 and (p - 1) % q == 0 and sum(1 for k in range(1, 20) if (p - 1) % q ** k == 0) % 2 == 1
                         for q in primes_upto(p))
        if expect_odd and odd is None:
            fails.append(("D2 parity", p))
        print(f"D2: p={p} d={d} N={N}: {len(types)} cycle types seen; N-cycle at (l,s)={ncycle}; "
              f"type with a p-part {pcyc}; odd type {odd if odd else 'NONE SEEN'}; "
              f"=> A_N <= G: {has_alt}; G = S_N: {odd is not None}; discriminant test predicts odd: {expect_odd}")


def d3():
    for p in (37, 73, 101):
        d, N = 2 * p, 2 * p - 4
        found = None
        for l in primes_upto(400):
            if (d * (d - 1) * (d - 2)) % l == 0 or l == 2:
                continue
            for s in roots_of_U(d, l):
                dq = ((d - 2) * d * pow(s, d - 1, l) - d * (d - 1) * pow(s, d - 2, l) + d) % l
                y, A, F, B, rem = data(d, l, s)
                if dq == 0 or rem != 0 or B.gcd(B.derivative()).degree() != 0:
                    continue
                _, fac = B.factor()
                t = tuple(sorted(g.degree() for g, e in fac))
                if (N - len(t)) % 2 == 1:
                    found = (l, s, t)
                    break
            if found:
                break
        if not found:
            fails.append(("D3", p))
        print(f"D3: p={p} d={d} N={N}: odd cycle type {found}")
    # plus-place residue of -(p-1)T at s = 1 is -(p-1)(2p-1) = -1 mod p
    for p in [q for q in primes_upto(101) if q >= 7]:
        if (-(p - 1) * (2 * p - 1)) % p != p - 1:
            fails.append(("D3 residue", p))
    print("D3: residue of -(p-1)T at the plus place is -1 for all primes 7..101 (non-square iff p = 3 mod 4)")


if __name__ == "__main__":
    n = d1()
    d2()
    d3()
    if fails or n == 0:
        print("FAIL:", fails[:20])
        sys.exit(1)
    print("PASS")
