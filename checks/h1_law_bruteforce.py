"""Independent exact check of the per-target law (Theorem 1 of "Extension degrees ...") and of the
fibre rule of Paper 05 (Theorem 2 (1), (2)) over finite fields.

For each (d, p, e) the ACTUAL integer polynomial map F_d = (P, Q, R), k = c = d - 2, is evaluated at
ALL points of F_{p^e}^3 and the number of preimages of EVERY target in F_p^3 (including r = 0) is counted.
This is compared with
  (i)   A(e) = sum of the degrees h | e of the multiplicity-one irreducible factors of
        f = w^d - w^2 - L w + M over F_p   (L = r Q0 / gamma, M = r^2 b P0 / gamma), own distinct-degree code;
  (ii)  the gcd formula  deg gcd(f, W) - deg gcd(f, f', W),  W = w^(p^e) - w;
  (iii) the number of simple roots of f in F_{p^e} counted by direct evaluation in the table field;
  and, for r = 0, with 1 + (number of simple roots in F_{p^e} of -v^2 - l v + u).
Nothing is imported from the existing checks.  Own code throughout:
  * P and Q are built from the binomial expansion of b A^c t^d - c t - t^2 and d A^c t^(d-1) - 2 t - c
    (integer coefficients, exact division by c m X^2 resp. c k X checked coefficient by coefficient);
  * F_{p^e} is a table field built here (search for a modulus and a generator of order p^e - 1);
  * for small fields the integer polynomials themselves are evaluated term by term at all points and
    compared with the chart formulas used for the large fields.
Usage: python -X utf8 h1_law_bruteforce.py [quick]
Prints PASS/FAIL; exit 1 on failure.
"""
import sys, time, itertools
from math import comb
import numpy as np
from flint import nmod_poly

fails = []


def check(cond, msg):
    if not cond:
        fails.append(msg)
        print('FAIL:', msg, flush=True)


# ---------------------------------------------------------------- integer polynomials P, Q, R
def build_integer_map(d):
    """dicts {(i,j,l): coeff} for X^i Y^j Z^l;  k = c = d-2, m = b k."""
    b, c = d - 1, d - 2
    k = c
    m = b * k

    def A_pow_t_pow(ea, et):
        # A = 1 + k X^2 Z - d k X Y,  t = 1 + m X Y
        out = {}
        for i in range(ea + 1):
            for j in range(ea + 1 - i):
                ca = comb(ea, i) * comb(ea - i, j) * k**i * (-d * k)**j
                for l in range(et + 1):
                    ct = comb(et, l) * m**l
                    key = (2 * i + j + l, j + l, i)
                    out[key] = out.get(key, 0) + ca * ct
        return out

    def add(u, v, s=1):
        w = dict(u)
        for key, val in v.items():
            w[key] = w.get(key, 0) + s * val
        return {key: val for key, val in w.items() if val}

    def scal(u, s):
        return {key: s * val for key, val in u.items()}

    t = {(0, 0, 0): 1, (1, 1, 0): m}
    t2 = {(0, 0, 0): 1, (1, 1, 0): 2 * m, (2, 2, 0): m * m}
    numP = add(add(scal(A_pow_t_pow(c, d), b), scal(t, c), -1), t2, -1)
    numQ = add(add(scal(A_pow_t_pow(c, d - 1), d), scal(t, 2), -1), {(0, 0, 0): c}, -1)
    P, Q = {}, {}
    for (i, j, l), val in numP.items():
        assert i >= 2 and val % (c * m) == 0, ('P not integral', d, (i, j, l), val)
        P[(i - 2, j, l)] = val // (c * m)
    for (i, j, l), val in numQ.items():
        assert i >= 1 and val % (c * k) == 0, ('Q not integral', d, (i, j, l), val)
        Q[(i - 1, j, l)] = val // (c * k)
    R = {(1, 0, 0): 1, (3, 0, 1): k, (2, 1, 0): -d * k}
    return P, Q, R


# ---------------------------------------------------------------- table field F_{p^e}
class GF:
    def __init__(self, p, e):
        self.p, self.e = p, e
        N = self.N = p**e
        found = False
        for tail in itertools.product(range(p), repeat=e):      # modulus x^e + tail (low -> high)
            if e > 1 and tail[0] == 0:
                continue

            def mul(a, bb, tail=tail):
                A = [(a // p**i) % p for i in range(e)]
                B = [(bb // p**i) % p for i in range(e)]
                prod = [0] * (2 * e - 1)
                for i in range(e):
                    if A[i]:
                        for j in range(e):
                            prod[i + j] = (prod[i + j] + A[i] * B[j]) % p
                for deg in range(2 * e - 2, e - 1, -1):
                    cf = prod[deg]
                    if cf:
                        prod[deg] = 0
                        for i in range(e):
                            prod[deg - e + i] = (prod[deg - e + i] - cf * tail[i]) % p
                return sum(prod[i] * p**i for i in range(e))

            for g in range(2 if N > 2 else 1, min(N, 4 * p + 2)):
                powers = [1]
                x = g
                while x != 1 and x != 0 and len(powers) < N:
                    powers.append(x)
                    x = mul(x, g)
                if x == 1 and len(powers) == N - 1:
                    found = True
                    break
            if found:
                break
        assert found, ('no field found', p, e)
        self.modulus_tail, self.gen = tail, g
        n1 = N - 1
        self.n1 = n1
        EXP = np.zeros(4 * n1 + 2, dtype=np.int32)
        EXP[:n1] = powers
        EXP[n1:2 * n1] = powers
        LOG = np.zeros(N, dtype=np.int32)
        LOG[np.array(powers)] = np.arange(n1)
        LOG[0] = 2 * n1          # log sums involving zero land in the zero region of EXP
        self.EXP, self.LOG = EXP, LOG
        a = np.arange(N)
        ADD = np.zeros((N, N), dtype=np.int32)
        NEG = np.zeros(N, dtype=np.int32)
        for i in range(e):
            da = (a // p**i) % p
            ADD += (((da[:, None] + da[None, :]) % p) * p**i).astype(np.int32)
            NEG += (((-da) % p) * p**i).astype(np.int32)
        self.ADD, self.NEG = ADD, NEG
        # sanity: distributivity and inverses on a sample
        rng = np.random.default_rng(1)
        s = rng.integers(0, N, size=(3, 2000))
        lhs = self.mul(s[0], self.add(s[1], s[2]))
        rhs = self.add(self.mul(s[0], s[1]), self.mul(s[0], s[2]))
        assert (lhs == rhs).all()
        nz = np.arange(1, N)
        assert (self.mul(nz, self.inv(nz)) == 1).all()

    def add(self, a, b):
        return self.ADD[a, b]

    def sub(self, a, b):
        return self.ADD[a, self.NEG[b]]

    def mul(self, a, b):
        return self.EXP[self.LOG[a] + self.LOG[b]]

    def cmul(self, c, a):
        return self.mul(np.int32(c % self.p), a)

    def pow(self, a, n):
        a = np.asarray(a)
        la = self.LOG[a].astype(np.int64)
        out = self.EXP[(la * n) % self.n1]
        return np.where(a == 0, 0, out).astype(np.int32)

    def inv(self, a):
        return self.EXP[(self.n1 - self.LOG[a]) % self.n1]


# ---------------------------------------------------------------- brute force fibre counts
def fibre_counts(d, F, plane_const):
    """counts[P0, Q0, r] = number of points of F^3 mapping to the base-field target (P0, Q0, r)."""
    p, N = F.p, F.N
    b, c = d - 1, d - 2
    k = c
    m = b * k
    counts = np.zeros(p**3, dtype=np.int64)
    el = np.arange(N, dtype=np.int32)
    Y = el[:, None]
    Z = el[None, :]
    one = np.int32(1)

    def tally(Pv, Qv, Rv):
        mask = (Pv < p) & (Qv < p) & (Rv < p)
        idx = (Pv[mask].astype(np.int64) * p + Qv[mask]) * p + Rv[mask]
        counts[:] += np.bincount(idx, minlength=p**3)

    # x = 0:  P = Z + C Y^2,  Q = -Y,  R = 0
    Pv = F.add(np.broadcast_to(Z, (N, N)), np.broadcast_to(F.cmul(plane_const, F.mul(Y, Y)), (N, N)))
    Qv = np.broadcast_to(F.NEG[Y], (N, N))
    tally(Pv, Qv, np.zeros((N, N), dtype=np.int32))
    for x in range(1, N):
        x = np.int32(x)
        xy = F.mul(x, el)                               # 1D in y
        t = F.add(one, F.cmul(m, xy))                   # 1D in y
        inner = F.sub(F.mul(x, Z), F.cmul(d, Y))        # 2D
        A = F.add(one, F.cmul(k, F.mul(x, inner)))      # 2D
        Rv = F.mul(x, A)
        Ac = F.pow(A, c)
        td1 = F.pow(t, d - 1)
        td = F.mul(td1, t)
        x2 = F.mul(x, x)
        numP = F.sub(F.sub(F.cmul(b, F.mul(Ac, td[:, None])), F.cmul(c, t)[:, None]), F.mul(t, t)[:, None])
        numQ = F.sub(F.sub(F.cmul(d, F.mul(Ac, td1[:, None])), F.cmul(2, t)[:, None]), np.int32(c % p))
        Pv = F.mul(numP, F.inv(F.cmul(c * m, x2)))
        Qv = F.mul(numQ, F.inv(F.cmul(c * k, x)))
        tally(Pv, Qv, Rv)
    return counts.reshape(p, p, p)


def eval_integer_poly(poly, F):
    """term-by-term evaluation of an integer polynomial at all points of F^3 (small fields only)."""
    N = F.N
    el = np.arange(N, dtype=np.int32)
    out = np.zeros((N, N, N), dtype=np.int32)
    cache = {}

    def pw(n):
        if n not in cache:
            cache[n] = F.pow(el, n) if n else np.ones(N, dtype=np.int32)
        return cache[n]
    for (i, j, l), val in poly.items():
        if val % F.p == 0:
            continue
        term = F.mul(F.mul(pw(i)[:, None, None], pw(j)[None, :, None]), pw(l)[None, None, :])
        out = F.add(out, F.cmul(val, term))
    return out


def fibre_counts_direct(d, F, P, Q, R):
    p = F.p
    Pv, Qv, Rv = (eval_integer_poly(g, F) for g in (P, Q, R))
    mask = (Pv < p) & (Qv < p) & (Rv < p)
    idx = (Pv[mask].astype(np.int64) * p + Qv[mask]) * p + Rv[mask]
    return np.bincount(idx, minlength=p**3).reshape(p, p, p)


# ---------------------------------------------------------------- predictions
def simple_profile(coeffs, p):
    """degrees of the multiplicity-one irreducible factors, by own distinct-degree splitting
    (gcd with w^(p^i) - w, no library factoriser)."""
    f = nmod_poly(coeffs, p)
    fp = f.derivative()
    g = f.gcd(fp) if not fp.is_zero() else f
    # squarefree part made of the factors of multiplicity exactly one: remove every root of gcd(f, f')
    s = f
    while True:
        h = s.gcd(g)
        if h.degree() <= 0:
            break
        s = s // h
    prof = []
    w = nmod_poly([0, 1], p)
    i = 0
    wp = w
    while s.degree() > 0:
        i += 1
        wp = pow(wp, p, s) if s.degree() > 0 else wp
        h = s.gcd(wp - w)
        if h.degree() > 0:
            assert h.degree() % i == 0
            prof += [i] * (h.degree() // i)
            s = s // h
            wp = wp % s if s.degree() > 0 else wp
        if 2 * i > s.degree() and s.degree() > 0:
            prof.append(s.degree())
            break
    return tuple(sorted(prof))


def A_gcd_formula(coeffs, p, e):
    f = nmod_poly(coeffs, p)
    w = nmod_poly([0, 1], p)
    W = w
    for _ in range(e):
        W = pow(W, p, f)
    W = W - w
    g1 = f.gcd(W) if not W.is_zero() else f
    fp = f.derivative()
    h = f.gcd(fp) if not fp.is_zero() else f
    g2 = h.gcd(W) if not W.is_zero() else h
    return g1.degree() - max(g2.degree(), 0)


def simple_roots_in_table_field(coeffs, F):
    """number of w in F with f(w) = 0 and f'(w) != 0, by evaluation (coeffs low -> high, integers mod p)."""
    el = np.arange(F.N, dtype=np.int32)
    val = np.zeros(F.N, dtype=np.int32)
    der = np.zeros(F.N, dtype=np.int32)
    for i, cf in enumerate(coeffs):
        if cf % F.p:
            val = F.add(val, F.cmul(cf, F.pow(el, i) if i else np.ones(F.N, dtype=np.int32)))
            if i >= 1 and (i * cf) % F.p:
                der = F.add(der, F.cmul(i * cf, F.pow(el, i - 1) if i > 1 else np.ones(F.N, dtype=np.int32)))
    return int(((val == 0) & (der != 0)).sum())


def run_case(d, p, emax, direct_limit=60):
    b, c = d - 1, d - 2
    k = c
    assert b % p and c % p, 'p must be good'
    P, Q, R = build_integer_map(d)
    # plane X = 0: P = Z + C Y^2, Q = -Y exactly (integer statement)
    P0 = {key: v for key, v in P.items() if key[0] == 0}
    Q0 = {key: v for key, v in Q.items() if key[0] == 0}
    check(set(P0) <= {(0, 0, 1), (0, 2, 0)} and P0.get((0, 0, 1)) == 1, f'P on X=0 is not Z + C Y^2, d={d}')
    check(Q0 == {(0, 1, 0): -1}, f'Q on X=0 is not -Y, d={d}')
    Cc = P0.get((0, 2, 0), 0)
    gam_inv = (c * k) % p                 # 1/gamma = c k
    profiles_seen = set()
    for e in range(1, emax + 1):
        t0 = time.time()
        F = GF(p, e)
        counts = fibre_counts(d, F, Cc)
        if F.N <= direct_limit:
            direct = fibre_counts_direct(d, F, P, Q, R)
            check((direct == counts).all(), f'chart formulas differ from the integer polynomials d={d} p={p} e={e}')
        bad = 0
        for P_0 in range(p):
            for Q_0 in range(p):
                for r in range(p):
                    got = int(counts[P_0, Q_0, r])
                    if r:
                        L = (r * Q_0 * gam_inv) % p
                        M = (r * r * b * P_0 * gam_inv) % p
                        coeffs = [M, (-L) % p, p - 1] + [0] * (d - 3) + [1]
                        prof = simple_profile(coeffs, p)
                        profiles_seen.add(prof)
                        a1 = sum(h for h in prof if e % h == 0)
                        a2 = A_gcd_formula(coeffs, p, e)
                        a3 = simple_roots_in_table_field(coeffs, F)
                        ssum = sum(prof)
                        allowed = {d, d - 2} if d % p == 0 else {d, d - 2, d - 3, d - 4}
                        if d in (3, 4):
                            allowed = allowed | {0}
                        if ssum not in allowed:
                            bad += 1
                            check(False, f'size {ssum} not allowed d={d} p={p} target {(P_0, Q_0, r)}')
                        if not (got == a1 == a2 == a3):
                            bad += 1
                            if bad < 4:
                                check(False, f'd={d} p={p} e={e} target {(P_0, Q_0, r)}: brute {got}, '
                                             f'profile {prof} -> {a1}, gcd {a2}, table roots {a3}')
                    else:
                        l = (Q_0 * gam_inv) % p
                        u = (b * P_0 * gam_inv) % p
                        coeffs = [u, (-l) % p, p - 1]
                        a3 = simple_roots_in_table_field(coeffs, F)
                        if got != 1 + a3 or got < 1:
                            bad += 1
                            if bad < 4:
                                check(False, f'd={d} p={p} e={e} target {(P_0, Q_0, 0)}: brute {got}, expected {1 + a3}')
        check(bad == 0, f'd={d} p={p} e={e}: {bad} mismatches')
        print(f'd={d} p={p} e={e} (|F|={F.N}, {F.N**3} source points, {p**3} targets): mismatches {bad}, '
              f'total preimages counted {int(counts.sum())}, {time.time() - t0:.1f}s', flush=True)
    print(f'   d={d} p={p}: profiles seen over F_{p}: {sorted(profiles_seen)}', flush=True)


CASES_QUICK = [(3, 3, 3), (3, 5, 2), (4, 5, 2), (5, 5, 2), (5, 7, 2), (6, 3, 4), (7, 7, 2), (9, 3, 3)]
CASES_FULL = [(3, 3, 5), (3, 5, 3), (3, 7, 3), (4, 5, 4), (4, 7, 3), (5, 5, 4), (5, 7, 3), (5, 11, 2),
              (6, 3, 6), (6, 7, 3), (7, 7, 3), (7, 11, 2), (8, 5, 3), (9, 3, 5), (9, 5, 3), (10, 5, 3), (10, 7, 2),
              (11, 7, 2), (12, 3, 5), (13, 5, 3)]

if __name__ == '__main__':
    quick = len(sys.argv) > 1 and sys.argv[1] == 'quick'
    cases = CASES_QUICK if quick else CASES_FULL
    print('cases (d, p, emax):', cases, flush=True)
    for d, p, emax in cases:
        run_case(d, p, emax)
    print('PASS' if not fails else 'FAIL', fails[:5])
    sys.exit(1 if fails else 0)
