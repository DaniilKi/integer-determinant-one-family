"""Irreducibility over Q of the ratio polynomial U_d, d = 2p, for every prime 7 <= p <= PMAX (default 3000).

Method (exact, independent of any factorisation over Z).  Hand fact (NOTES.md, section 3; checked for
7 <= p <= 101 in b1_twice_prime_local.py): over Q_p the polynomial U is a product of two Eisenstein-type
irreducible factors of degrees p-3 and p-1, so a nontrivial factorisation over Q has degrees exactly
(p-3, p-1).  The script first re-checks the two facts that this uses for the given p:
   U = -2 (s-1)^(p-3) (s+1)^(p-1) mod p,   v_p(U(1)) = v_p(U(-1)) = 1,   leading coefficient a p-unit.
Certificate: a prime l not dividing the leading coefficient d-2 such that no sub-multiset of the
degrees of the irreducible factors of U mod l sums to p-3.  Then U is irreducible over Q.
Prints the largest certificate prime used, PASS/FAIL; exits non-zero on failure.
Usage: python b1b_irreducible_range.py [PMAX]
"""
import sys
from math import isqrt
from flint import nmod_poly

PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3000


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    return [i for i in range(n + 1) if sieve[i]]


SMALL = primes_upto(2000)


def U_mod(d, l):
    y = nmod_poly([0, 1], l)
    Q = (d - 2) * y ** d - d * y ** (d - 1) + d * y - (d - 2)
    U, rem = divmod(Q, (y - 1) ** 3 * (y + 1))
    assert rem == 0
    return U, y


def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def certificate(p):
    d = 2 * p
    # local preconditions at p
    U, y = U_mod(d, p)
    if U != -2 * (y - 1) ** (p - 3) * (y + 1) ** (p - 1):
        return None
    if vp(d * (d - 1) * (d - 2) // 12, p) != 1 or vp(d * (d - 2) // 4, p) != 1 or (d - 2) % p == 0:
        return None
    for l in SMALL:
        if (d - 2) % l == 0 or l == p or l == 2:
            continue
        U, y = U_mod(d, l)
        if U.degree() != d - 4:
            continue
        _, fac = U.factor()
        sums = 1                      # bitset of reachable subset sums
        for g, e in fac:
            for _ in range(e):
                sums |= sums << g.degree()
        if not (sums >> (p - 3)) & 1:
            return l
    return None


if __name__ == "__main__":
    ps = [p for p in primes_upto(PMAX) if p >= 7]
    worst, bad = 0, []
    for p in ps:
        l = certificate(p)
        if l is None:
            bad.append(p)
        else:
            worst = max(worst, l)
    print(f"primes 7 <= p <= {PMAX}: {len(ps)} tested, largest certificate prime l = {worst}")
    if bad:
        print("FAIL: no certificate for p in", bad)
        sys.exit(1)
    print(f"PASS: U_(2p) is irreducible over Q for all {len(ps)} primes 7 <= p <= {PMAX}")
