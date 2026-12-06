"""Exact check of the integer family for d = 3..8 (Paper 05).
b=d-1, c=d-2, k=c (the paper's normalisation); also k=c*b^max(0,d-4) for d<=6.
(1) P,Q are integer polynomials (exact division over Z), R=X*A; (2) Jacobian determinant == 1 as a polynomial;
(3) d*h - v*h' equals the stated quadratic; (4) over F_ell (ell=101) the fibre of EVERY target (r=0 included),
brute-forced over all of F_ell^3, equals the number of simple roots of h in F_ell (+1 over r=0);
(5) over the algebraic closure of F_ell the number of simple roots of F(w)=w^d-w^2-Lw+M, for all ell^2
targets (L,M), lies in {d,d-2,d-3,d-4} (or 0 when that value is d-3,d-4 omitted... only 0 for d=3,4).
Prints PASS or FAIL; exit status 1 on failure.
"""
import sys
import numpy as np
from sympy import symbols, Poly, ZZ, expand, diff, Matrix

X, Y, Z, v, l_, u_, a_ = symbols('X Y Z v l u a')
ELL = 101


def build(d, k):
    b, c = d - 1, d - 2
    m = b * k
    A = 1 + k * X * (X * Z - d * Y)
    t = 1 + m * X * Y
    gens = (X, Y, Z)
    nP = Poly(expand(b * A**c * t**d - c * t - t**2), *gens, domain=ZZ)
    nQ = Poly(expand(d * A**c * t**(d - 1) - 2 * t - c), *gens, domain=ZZ)
    dP = Poly(c * m * X**2, *gens, domain=ZZ)
    dQ = Poly(c * k * X, *gens, domain=ZZ)
    P, rP = nP.div(dP)
    Q, rQ = nQ.div(dQ)
    assert rP.is_zero and rQ.is_zero, "P or Q not integral"
    assert (P * dP - nP).is_zero and (Q * dQ - nQ).is_zero
    R = Poly(expand(X * A), *gens, domain=ZZ)
    return b, c, m, P, Q, R


def det_is_one(P, Q, R):
    J = Matrix([[f.diff(x).as_expr() for x in (X, Y, Z)] for f in (P, Q, R)])
    return expand(J.det(method='berkowitz')) == 1


def eval_grid(P, ell, grids):
    maxdeg = [max(mon[i] for mon, _ in P.terms()) for i in range(3)]
    pw = []
    for g, md in zip(grids, maxdeg):
        L = [np.ones_like(g)]
        for _ in range(md):
            L.append((L[-1] * g) % ell)
        pw.append(L)
    out = np.zeros(grids[0].shape, dtype=np.int64)
    for (i, j, kk), co in P.terms():
        co = int(co) % ell
        if co:
            out = (out + co * ((pw[0][i] * pw[1][j] % ell) * pw[2][kk] % ell)) % ell
    return out


def trim(a, ell):
    while a and a[-1] % ell == 0:
        a.pop()
    return a


def pmod(a, bp, ell):
    a = a[:]
    inv = pow(bp[-1], -1, ell)
    while len(a) >= len(bp):
        q = a[-1] * inv % ell
        s = len(a) - len(bp)
        for i, cf in enumerate(bp):
            a[s + i] = (a[s + i] - q * cf) % ell
        trim(a, ell)
    return a


def pgcd(a, bp, ell):
    a, bp = trim(a[:], ell), trim(bp[:], ell)
    while bp:
        a, bp = bp, pmod(a, bp, ell)
    inv = pow(a[-1], -1, ell)
    return [x * inv % ell for x in a]


def pdiv(a, bp, ell):
    a = a[:]
    q = [0] * max(len(a) - len(bp) + 1, 1)
    inv = pow(bp[-1], -1, ell)
    while len(a) >= len(bp):
        c0 = a[-1] * inv % ell
        s = len(a) - len(bp)
        q[s] = c0
        for i, cf in enumerate(bp):
            a[s + i] = (a[s + i] - c0 * cf) % ell
        trim(a, ell)
    assert not a
    return trim(q, ell)


def simple_root_count(F, ell):
    """number of roots of multiplicity exactly one over the algebraic closure (ell > deg F)."""
    F = trim([x % ell for x in F], ell)
    dF = trim([(i * F[i]) % ell for i in range(1, len(F))], ell)
    g = pgcd(F, dF, ell) if dF else F
    if len(g) == 1:
        return len(F) - 1
    rad = pdiv(F, g, ell)
    common = pgcd(rad, g, ell)
    return (len(rad) - 1) - (len(common) - 1)


def run(d, k, full):
    b, c, m, P, Q, R = build(d, k)
    res = dict(d=d, k=k, det_is_one=det_is_one(P, Q, R))
    hh = a_ * v**d - v**2 - l_ * v + u_ / b
    res['quadratic_identity'] = expand(d * hh - v * diff(hh, v)) == expand(-(d - 2) * v**2 - (d - 1) * l_ * v + d * u_ / b)
    if not full:
        return res
    ell = ELL
    gam_inv = (c * k) % ell                      # 1/gamma = c*k
    g = np.arange(ell, dtype=np.int64)
    grids = np.meshgrid(g, g, g, indexing='ij')
    Pv, Qv, Rv = (eval_grid(f, ell, grids) for f in (P, Q, R))
    hist = np.bincount((Pv * ell * ell + Qv * ell + Rv).ravel(), minlength=ell**3).reshape(ell, ell, ell)
    pred = np.zeros((ell, ell, ell), dtype=np.int64)
    b_over_gam_inv = pow(b * gam_inv % ell, -1, ell)
    for r in range(ell):
        rc = pow(r, c, ell)
        for vv in range(ell):
            base = (rc * pow(vv, d, ell) - vv * vv) % ell
            hp = (d * rc * pow(vv, d - 1, ell) - 2 * vv) % ell
            for q in range(ell):
                ql = q * gam_inv % ell           # q/gamma
                if (hp - ql) % ell == 0:
                    continue
                p = (-(base - ql * vv)) % ell * b_over_gam_inv % ell
                pred[p, q, r] += 1
    pred[:, :, 0] += 1
    res['bruteforce_fibres_match'] = bool((hist == pred).all())
    res['max_fibre_over_Fell'] = int(hist.max())
    return res


def closure_counts(d, ell=ELL):
    vals = {}  # value -> number of targets (L,M) in F_ell^2
    for L in range(ell):
        for M in range(ell):
            F = [M, (-L) % ell, ell - 1] + [0] * (d - 3) + [1]
            n = simple_root_count(F, ell)
            vals[n] = vals.get(n, 0) + 1
    return dict(sorted(vals.items()))


def main():
    fails = []
    for d in range(3, 9):
        ks = {d - 2}
        if d <= 6:
            ks.add((d - 2) * (d - 1)**max(0, d - 4))
        for k in sorted(ks):
            r = run(d, k, full=(k == d - 2))
            print(r, flush=True)
            if not (r['det_is_one'] and r['quadratic_identity']):
                fails.append(('det/quad', d, k))
            if 'bruteforce_fibres_match' in r and not r['bruteforce_fibres_match']:
                fails.append(('fibre', d, k))
        vals = {}
        for ell in (101, 103, 107, 109, 113, 127, 131):
            cc = closure_counts(d, ell)
            print('  d=%d ell=%d simple-root counts over closure, r=1: %s' % (d, ell, cc), flush=True)
            for key, num in cc.items():
                vals[key] = vals.get(key, 0) + num
        if not set(vals) <= {d, d - 2, d - 3, d - 4, 0}:
            fails.append(('counts', d))
        if d >= 5 and not {d, d - 2, d - 3, d - 4} <= set(vals):
            fails.append(('counts-attained', d))
        if d <= 4 and 0 not in vals:
            fails.append(('hole-missing', d))
        if d >= 5 and 0 in vals:
            fails.append(('unexpected-hole', d))
    print('PASS' if not fails else 'FAIL', fails)
    sys.exit(1 if fails else 0)


if __name__ == '__main__':
    main()
