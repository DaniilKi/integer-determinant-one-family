"""Shared exact helpers for the extension-degree checks (own code, sympy galoistools for factoring)."""
from math import gcd
from functools import reduce
from sympy import ZZ, primerange
from sympy.polys.galoistools import gf_factor, gf_gcd, gf_diff, gf_pow_mod, gf_sub, gf_from_int_poly, gf_degree


def lcm(a, b):
    return a * b // gcd(a, b)


def lcm_list(xs):
    return reduce(lcm, xs, 1)


def Fpoly(d, L, M, q):
    """F(w) = w^d - w^2 - L w + M over F_q, as sympy gf list (high degree first)."""
    f = [0] * (d + 1)
    f[0] = 1
    f[d - 2] = (-1) % q
    f[d - 1] = (-L) % q
    f[d] = M % q
    return f


def profile(f, q):
    """degrees of the irreducible factors of f that occur with multiplicity exactly one, sorted."""
    _, facs = gf_factor(f, q, ZZ)
    return tuple(sorted(gf_degree(g) for g, mult in facs if mult == 1))


def A_gcd(f, e, q):
    """A(e) = deg gcd(F, W) - deg gcd(F, F', W), W = w^(q^e) - w mod F  (the formula in the paper)."""
    n = gf_degree(f)
    w = [1, 0]
    W = gf_pow_mod(w, q**e, f, q, ZZ)
    W = gf_sub(W, w, q, ZZ)
    g1 = gf_gcd(f, W, q, ZZ) if W else f
    fp = gf_diff(f, q, ZZ)
    h = gf_gcd(f, fp, q, ZZ)
    g2 = gf_gcd(h, W, q, ZZ) if W else h
    return gf_degree(g1) - gf_degree(g2)


def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest


def antichain(profiles):
    """divisibility-minimal E such that every profile (set of parts) contains a divisor of E."""
    # drop dominated profiles (a profile that is a superset of another is implied)
    ps = sorted({frozenset(p) for p in profiles}, key=len)
    keep = []
    for p in ps:
        if not any(k <= p for k in keep):
            keep.append(p)
    cur = {1}
    for p in keep:
        new = set()
        for E in cur:
            if any(E % h == 0 for h in p):
                new.add(E)
            else:
                for h in p:
                    new.add(lcm(E, h))
        cur = prune(new)
    return sorted(cur)


def prune(S):
    S = sorted(S)
    out = []
    for x in S:
        if not any(x % y == 0 for y in out):
            out.append(x)
    return set(out)


def admissible(E, sizes):
    """True iff every partition of every n in sizes has a part dividing E.
    A failing partition exists iff n is a sum (repetitions allowed) of integers j>=2, j<=n, j not dividing E."""
    for n in sizes:
        if n <= 0:
            continue
        S = [j for j in range(2, n + 1) if E % j != 0]
        reach = [False] * (n + 1)
        reach[0] = True
        for t in range(1, n + 1):
            reach[t] = any(t >= j and reach[t - j] for j in S)
        if reach[n]:
            return False
    return True


def sizes_of(d):
    return [n for n in (d, d - 2, d - 3, d - 4) if n > 0]
