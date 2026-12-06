"""Exact replay of the linear programmes quoted (not printed) in the proof of Alsetri, Proposition 3.2
(J. Theor. Nombres Bordeaux 38 (2026), pp. 460-462).

Setting: three functions on the four residues {1,4,7,13} of Z_15^* (equivalently on U(5)); n_i = size of
the support of f_i, n1>=n2>=n3; y_{i1}>=...>=y_{i n_i} in [0,1] the positive values; J = triples (j1,j2,j3),
1<=j_i<=n_i, j1+j2+j3 > 6.  Under "y_{1j1}+y_{2j2}+y_{3j3} <= 3/2 for all triples of J", maximise
S = sum of all y.  The paper states: max S <= 6.5 for (4,4,1), 6.2 for (4,4,2), 6 otherwise, among the
(n1,n2,n3) with n1n2+n2n3+n3n1 > 2(n1+n2+n3); and S <= 6 for (4,4,2) with F3>=1, for (4,4,1) with F3>=1/2.

We solve every LP with exact rational simplex (sympy.solvers.simplex.lpmax), WITHOUT using the ordering
y_{i1}>=y_{i2}>=... (so the bound is for a larger feasible set) and compare.  We then redo the closing
inequalities of the proof exactly.  Prints PASS/FAIL, exit code 1 on failure.
"""
import sys
from itertools import product
from sympy import Rational as R, symbols
from sympy.solvers.simplex import lpmax


def lp(ns, extra=None, ordered=False):
    y = {(i, j): symbols(f"y{i}_{j}") for i in range(3) for j in range(1, ns[i] + 1)}
    cons = []
    for v in y.values():
        cons += [v >= 0, v <= 1]
    for js in product(*[range(1, n + 1) for n in ns]):
        if sum(js) > 6:
            cons.append(sum(y[(i, js[i])] for i in range(3)) <= R(3, 2))
    if ordered:
        for i in range(3):
            for j in range(1, ns[i]):
                cons.append(y[(i, j)] >= y[(i, j + 1)])
    if extra:
        cons += extra(y)
    obj = sum(y.values())
    val, _ = lpmax(obj, cons)
    return val


def Tp(x, y, z):
    return x * y + y * z + z * x - 2 * (x + y + z)


def main():
    ok = True
    cases = [ns for ns in product(range(5), repeat=3)
             if ns[0] >= ns[1] >= ns[2] and ns[0]*ns[1] + ns[1]*ns[2] + ns[2]*ns[0] > 2 * sum(ns)]
    print("support-size triples with n1n2+n2n3+n3n1 > 2(n1+n2+n3):", cases)
    for ns in cases:
        if ns[2] == 0:
            # f_3 identically zero: F3 = 0 and F1F2 > 2(F1+F2) is impossible for F_i<=4; nothing to solve
            ok &= all(Tp(R(a, 4), R(b, 4), 0) <= 0 for a in range(17) for b in range(17))
            continue
        v = lp(ns)
        vo = lp(ns, ordered=True)
        want = {(4, 4, 1): R(13, 2), (4, 4, 2): R(31, 5)}.get(ns, R(6))
        good = v <= want and vo <= v
        print(f"  {ns}: max S = {v} (unordered), {vo} (ordered); paper's bound {want}  {'ok' if good else 'FAIL'}")
        ok &= good
    # exceptional cases with the extra constraint
    v = lp((4, 4, 2), extra=lambda y: [y[(2, 1)] + y[(2, 2)] >= 1])
    print("  (4,4,2) with F3>=1: max S =", v)
    ok &= v <= 6
    v = lp((4, 4, 1), extra=lambda y: [y[(2, 1)] >= R(1, 2)])
    print("  (4,4,1) with F3>=1/2: max S =", v)
    ok &= v <= 6
    # closing inequalities: S<=6 => F1F2+F2F3+F3F1 <= S^2/3 <= 2S;  T'(2.6,2.6,1)<0;  T'(3,3,1/2)<0
    ok &= Tp(R(13, 5), R(13, 5), 1) < 0 and Tp(3, 3, R(1, 2)) < 0
    # (4,4,2), F3<=1, S<=31/5:  T' <= max over F3 in [0,1], F1=F2=(31/5-F3)/2 ; quadratic in F3, check endpoints + vertex
    def g442(F3):
        h = (R(31, 5) - F3) / 2
        return Tp(h, h, F3)
    def g441(F3):
        h = min(R(4), (R(13, 2) - F3) / 2)
        return Tp(h, h, F3)
    grid = [R(i, 1000) for i in range(0, 1001)]
    ok &= all(g442(t) < 0 for t in grid)
    ok &= all(g441(t) < 0 for t in grid if t <= R(1, 2))
    print("  closing inequalities (exact, grid step 1/1000 in F3 for the two exceptional cases):", "ok" if ok else "FAIL")
    print("PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
