"""Paper 05, Theorem 1 for general k: for d = 3..DMAX and several positive multiples k of c = d - 2
(k = c, 2c, 3c, 5c, 7c and the research record's k = c * b^max(0, d-4)), with m = b k:
  * P = (b A^c t^d - c t - t^2) / (c m X^2) and Q = (d A^c t^(d-1) - 2 t - c) / (c k X) have integer coefficients
    (coefficientwise exact division, monomial divisibility checked);
  * det d(P,Q,R)/d(X,Y,Z) = 1 identically, computed with own exact dictionary arithmetic over Z;
  * on X = 0: Q = -Y and P = Z + C Y^2;
  * negative control: for k NOT a multiple of c (k = c + 1, d >= 4) integrality is reported (it is expected to fail
    for at least one d; this only shows the hypothesis c | k is not vacuous).
Own code; independent of checks/check_integer_family.py (which uses SymPy division).
Usage: python -X utf8 h3_general_k.py [DMAX]   Prints PASS/FAIL; exit 1 on failure.
"""
import sys
from math import comb

fails = []


def check(cond, msg):
    if not cond:
        fails.append(msg)
        print('FAIL:', msg, flush=True)


def padd(u, v, s=1):
    w = dict(u)
    for key, val in v.items():
        w[key] = w.get(key, 0) + s * val
    return {key: val for key, val in w.items() if val}


def pmul(u, v):
    w = {}
    for (a, b, c), x in u.items():
        for (e, f, g), y in v.items():
            key = (a + e, b + f, c + g)
            w[key] = w.get(key, 0) + x * y
    return {key: val for key, val in w.items() if val}


def pdiff(u, i):
    w = {}
    for key, val in u.items():
        if key[i]:
            nk = list(key)
            nk[i] -= 1
            w[tuple(nk)] = w.get(tuple(nk), 0) + val * key[i]
    return w


def numerators(d, k):
    b, c = d - 1, d - 2
    m = b * k

    def A_pow_t_pow(ea, et):
        out = {}
        for i in range(ea + 1):
            for j in range(ea + 1 - i):
                ca = comb(ea, i) * comb(ea - i, j) * k**i * (-d * k)**j
                for l in range(et + 1):
                    key = (2 * i + j + l, j + l, i)
                    out[key] = out.get(key, 0) + ca * comb(et, l) * m**l
        return out
    t = {(0, 0, 0): 1, (1, 1, 0): m}
    t2 = {(0, 0, 0): 1, (1, 1, 0): 2 * m, (2, 2, 0): m * m}
    numP = padd(padd({key: b * v for key, v in A_pow_t_pow(c, d).items()}, {key: c * v for key, v in t.items()}, -1), t2, -1)
    numQ = padd(padd({key: d * v for key, v in A_pow_t_pow(c, d - 1).items()}, {key: 2 * v for key, v in t.items()}, -1),
                {(0, 0, 0): c}, -1)
    return numP, numQ


def integral_map(d, k):
    b, c = d - 1, d - 2
    m = b * k
    numP, numQ = numerators(d, k)
    okP = all(key[0] >= 2 and v % (c * m) == 0 for key, v in numP.items())
    okQ = all(key[0] >= 1 and v % (c * k) == 0 for key, v in numQ.items())
    if not (okP and okQ):
        return None
    P = {(i - 2, j, l): v // (c * m) for (i, j, l), v in numP.items()}
    Q = {(i - 1, j, l): v // (c * k) for (i, j, l), v in numQ.items()}
    R = {(1, 0, 0): 1, (3, 0, 1): k, (2, 1, 0): -d * k}
    return P, Q, R


def det3(P, Q, R):
    g = [[pdiff(f, i) for i in range(3)] for f in (P, Q, R)]
    total = {}
    for (i, j, l), sgn in (((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1), ((0, 2, 1), -1), ((1, 0, 2), -1), ((2, 1, 0), -1)):
        total = padd(total, pmul(pmul(g[0][i], g[1][j]), g[2][l]), sgn)
    return total


if __name__ == '__main__':
    dmax = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    print('parameters: d = 3..%d, k in {c, 2c, 3c, 5c, 7c, c*b^max(0,d-4)}' % dmax, flush=True)
    for d in range(3, dmax + 1):
        b, c = d - 1, d - 2
        ks = sorted({c, 2 * c, 3 * c, 5 * c, 7 * c, c * b**max(0, d - 4)})
        for k in ks:
            mp = integral_map(d, k)
            check(mp is not None, f'not integral d={d} k={k}')
            if mp is None:
                continue
            P, Q, R = mp
            D = det3(P, Q, R)
            check(D == {(0, 0, 0): 1}, f'determinant not 1 at d={d} k={k}')
            P0 = {key: v for key, v in P.items() if key[0] == 0}
            Q0 = {key: v for key, v in Q.items() if key[0] == 0}
            check(Q0 == {(0, 1, 0): -1}, f'Q(0,Y,Z) != -Y at d={d} k={k}')
            check(set(P0) <= {(0, 0, 1), (0, 2, 0)} and P0.get((0, 0, 1)) == 1, f'P(0,Y,Z) != Z + C Y^2 at d={d} k={k}')
            print(f'd={d} k={k}: integral, det = 1, terms P {len(P)} Q {len(Q)}, P(0,Y,Z) = Z + ({P0.get((0, 2, 0), 0)}) Y^2', flush=True)
    bad = [d for d in range(4, dmax + 1) if integral_map(d, d - 1) is None]
    print('negative control k = c + 1 (not a multiple of c): integrality fails for d in', bad, flush=True)
    check(len(bad) > 0, 'negative control did not fail anywhere')
    print('PASS' if not fails else 'FAIL', fails[:5])
    sys.exit(1 if fails else 0)
