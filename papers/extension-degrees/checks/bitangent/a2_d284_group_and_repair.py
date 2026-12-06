"""Task A(ii): independent exact rebuild of the degree-284 data of BITANGENT_SPLIT.md, section 1.

Checks
  1. U = Q/((s-1)^3 (s+1)) for d = 284 = 283+1: U(1+t) is Eisenstein at 283 (leading coefficient a unit,
     all lower coefficients divisible by 283, constant term U(1) = d(d-1)(d-2)/12 not divisible by 283^2),
     hence U is irreducible over Q.  Cross-check: FLINT's factorisation over Z has one factor.
  2. Good primes 17 and 31: s = 12 resp. s = 8 is a simple root of U; B_s is squarefree with irreducible
     factor degrees [280] resp. [3, 277]; irreducibility re-proved by a Rabin test with iterated Frobenius.
  3. The numerical facts used by the group argument (277 prime, 277 > 140, 280-277 = 3, parity).
  4. Partition arithmetic: lcm(1..284) without 61,67,73,79 misses only size 280; the seven-prime deletion
     misses only 280, exactly through six four-prime lists; the least multiplier restoring every realised
     list is 4087 = 61*67 and that multiplier leaves no failing partition of 284, 282, 281, 280.
Exact arithmetic only.  Prints PASS/FAIL and exits non-zero on failure.
"""
import sys
from itertools import combinations_with_replacement
from math import gcd, lcm, isqrt, prod
from flint import fmpz_poly, nmod_poly

d = 284
PR = d - 1
checks = []


def ok(name, cond):
    checks.append((name, bool(cond)))
    print(("ok   " if cond else "FAIL ") + name)


def is_prime(n):
    return n > 1 and all(n % t for t in range(2, isqrt(n) + 1))


def prime_divisors(n):
    return [t for t in range(2, n + 1) if n % t == 0 and is_prime(t)]


# ---------- 1. Eisenstein ----------
x = fmpz_poly([0, 1])
Q = (d - 2) * x ** d - d * x ** (d - 1) + d * x - (d - 2)
U, rem = divmod(Q, (x - 1) ** 3 * (x + 1))
ok("283 is prime", is_prime(PR))
ok("Q = (s-1)^3 (s+1) U exactly, deg U = 280, leading coefficient d-2", rem == 0 and U.degree() == 280 and int(U[280]) == d - 2)
ok("U(1) != 0 and U(-1) != 0 (multiplicities exactly 3 and 1)", int(U(1)) != 0 and int(U(-1)) != 0)
ok("U(1) = d(d-1)(d-2)/12", int(U(1)) == d * (d - 1) * (d - 2) // 12)
# Taylor shift U(1+t)
shift = [0] * 281
coeffs = [int(U[i]) for i in range(281)]
# Horner-style Taylor shift by 1, exact integers
sh = coeffs[:]
for i in range(280):
    for j in range(279, i - 1, -1):
        sh[j] += sh[j + 1]
ok("Taylor shift reproduces U(1) as constant term", sh[0] == int(U(1)))
ok("Eisenstein at 283 for U(1+t): lead unit, lower coefficients divisible, constant not by 283^2",
   sh[280] % PR != 0 and all(sh[j] % PR == 0 for j in range(280)) and sh[0] % (PR * PR) != 0)
cont, fz = U.factor()
ok("FLINT factorisation of U over Z: a single irreducible factor of degree 280",
   len(fz) == 1 and fz[0][1] == 1 and fz[0][0].degree() == 280)


# ---------- 2. two reductions ----------
def frobenius_irreducible(g, ell):
    n = g.degree()
    y = nmod_poly([0, 1], ell)
    xg = y % g
    table = [xg]
    h = xg
    for _ in range(n):
        h = h.pow_mod(ell, g)
        table.append(h)
    if table[n] != xg:
        return False
    return all(g.gcd(table[n // r] - xg).degree() == 0 for r in prime_divisors(n))


def reduction(ell, s, expected):
    y = nmod_poly([0, 1], ell)
    good = gcd(ell, d * (d - 1) * (d - 2)) == 1
    Ul = nmod_poly([int(c) % ell for c in U.coeffs()], ell)
    simple_root = Ul(s) == 0 and Ul.derivative()(s) != 0 and s % ell not in (1, ell - 1, 0)
    A = d * (pow(s, d - 1, ell) - 1) * pow(2 * (s - 1), -1, ell) % ell
    F = y ** d - A * y ** 2 - (d - 2 * A) * y + (d - 1 - A)
    B, r = divmod(F, (y - 1) ** 2 * (y - s) ** 2)
    sqfree = B.gcd(B.derivative()).degree() == 0 and B(1) != 0 and B(s) != 0
    _, fac = B.factor()
    degs = sorted(g.degree() for g, e in fac)
    irr = all(e == 1 and frobenius_irreducible(g, ell) for g, e in fac)
    ok(f"prime {ell}: good, s={s} simple root of U, B_s squarefree of degree 280, degrees {degs} = {expected}, Rabin test",
       good and simple_root and r == 0 and B.degree() == 280 and sqfree and degs == expected and irr)


reduction(17, 12, [280])
reduction(31, 8, [3, 277])

# ---------- 3. group-theory numerics ----------
ok("277 is prime, 277 > 280/2, 280-277 = 3 fixed points, gcd(3,277)=1 (cube isolates the 277-cycle)",
   is_prime(277) and 277 > 140 and 280 - 277 == 3 and gcd(3, 277) == 1)
ok("a 280-cycle is an odd permutation (even length)", (280 - 1) % 2 == 1)
ok("cycle type (61,67,73,79) is even and sums to 280", sum((61, 67, 73, 79)) == 280 and sum(c - 1 for c in (61, 67, 73, 79)) % 2 == 0)


# ---------- 4. partition arithmetic ----------
def failing_sizes(E, sizes=(284, 282, 281, 280)):
    """Sizes having a partition into parts 2..n none of which divides E (Boolean knapsack)."""
    reach = [True] + [False] * 284
    for part in range(2, 285):
        if E % part:
            for n in range(part, 285):
                reach[n] = reach[n] or reach[n - part]
    return [n for n in sizes if reach[n]]


Lam = lcm(*range(1, 285))
four = (61, 67, 73, 79)
ok("61,67,73,79 are primes = 1 mod 3, each > 284/5, each to the first power in lcm(1..284)",
   all(is_prime(q) and q % 3 == 1 and 5 * q > 284 and Lam % (q * q) != 0 for q in four))
E4 = Lam // prod(four)
ok("lcm(1..284) without 61,67,73,79: failing sizes are exactly [280]", failing_sizes(E4) == [280])
seven = (61, 67, 73, 79, 97, 103, 109)
E7 = Lam // prod(seven)
ok("lcm(1..284) without the seven primes: failing sizes are exactly [280]", failing_sizes(E7) == [280])
# all multisets of the seven primes with sum 280 (any number of summands)
all_sums = [c for k in range(1, 5) for c in combinations_with_replacement(seven, k) if sum(c) == 280]
expected_lists = [(61, 61, 61, 97), (61, 61, 79, 79), (61, 67, 73, 79), (61, 73, 73, 73), (67, 67, 67, 79), (67, 67, 73, 73)]
ok("sums of the seven primes equal to 280: exactly the six four-term lists (5 terms exceed 284)",
   sorted(all_sums) == sorted(expected_lists) and 5 * 61 > 284)
ok("all six lists are even permutations (four odd cycles)", all(sum(q - 1 for q in l) % 2 == 0 for l in expected_lists))


def hits_all(mu):
    return all(any(mu % q == 0 for q in l) for l in expected_lists)


least = next(mu for mu in range(1, 5000) if hits_all(mu))
ok("least multiplier mu with a prime of every list dividing mu is 4087 = 61*67", least == 4087 and 61 * 67 == 4087)
ok("E7*4087 has no failing partition of 284, 282, 281, 280", failing_sizes(E7 * 4087) == [])
ok("every proper divisor-free smaller multiplier fails a list (checked mu = 1..4086 directly)",
   all(not hits_all(mu) for mu in range(1, 4087)))

bad = [n for n, c in checks if not c]
print(f"parameters: d={d}, primes 17 (s=12) and 31 (s=8), seven deleted primes {seven}")
if bad:
    print("FAIL:", bad)
    sys.exit(1)
print(f"PASS ({len(checks)} checks)")
