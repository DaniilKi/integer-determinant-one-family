"""Independent exact checks for the two-target residue inequality (ODD_RATE sections 1-3).

All arithmetic is exact: Fractions in parts A and G, and integers after clearing a
common denominator D (f = v/D, v integer) in the exhaustive/vectorised parts.

T(x,y,z) = xy+yz+zx-(x+y+z)/2.  With x=a/D etc.:  2 D^2 T = 2(ab+bc+ca) - D(a+b+c).
"good target t":  exists units x+y+z = t with f(x)f(y)f(z)>0 and f(x)+f(y)+f(z)>3/2.

Parts
 A  T>0 consequences and the mixed-choice lemma (Fractions, grid step 1/4; ints, step 1/8)
 B  Statement L on U(15), exhaustive over values {0,1/4,1/2,3/4,1}
 C  Alsetri Lemma 2.1 with n=6 on the grid step 1/20 (exhaustive) -- evidence for the import
 D  Alsetri Lemma 2.2 with n=10 on random near-critical inputs    -- evidence for the import
 E  Alsetri Prop 3.2 in its U(5) form, exhaustive over {0,1/2,1}, random step 1/8
 F  Statement L on U(21), U(105) (random + adversarial), brute force
 G  Constructive replay of the proof on U(1155) (labels at 3, ranks at 7, lift at 11, close at 5)
    with Fractions, every target of the guaranteed classes, cross-checked by brute force.

Prints PASS/FAIL; exits non-zero on failure.  Seeded; run time about 2-4 minutes.
"""
import sys
import random
from fractions import Fraction as Fr
from itertools import product, combinations_with_replacement
from math import gcd

import numpy as np

SEED = 20261206
FAILS = []


def report(name, ok, detail=""):
    print(f"[{'ok' if ok else 'FAIL'}] {name} {detail}")
    if not ok:
        FAILS.append(name)


def T(x, y, z):
    return x * y + y * z + z * x - (x + y + z) / 2


# ---------------------------------------------------------------- A
def part_A():
    grid = [Fr(i, 4) for i in range(5)]
    n_pos = 0
    ok = True
    for x, y, z in product(grid, repeat=3):
        if T(x, y, z) > 0:
            n_pos += 1
            ok &= min(x, y, z) > 0 and x + y > Fr(1, 2) and y + z > Fr(1, 2) and z + x > Fr(1, 2)
            ok &= x + y + z > Fr(3, 2)
            for x2, y2, z2 in product(grid, repeat=3):       # monotone on the grid
                if x2 >= x and y2 >= y and z2 >= z:
                    ok &= T(x2, y2, z2) >= T(x, y, z)
    report("A1 T>0 => positive entries, pair sums >1/2, total >3/2, monotone (grid 1/4)", ok, f"{n_pos} points with T>0")

    labels = list(product("AB", repeat=3))
    even = [l for l in labels if l.count("A") % 2 == 0]       # BBB, AAB, ABA, BAA
    odd = [l for l in labels if l.count("A") % 2 == 1]        # AAA, ABB, BAB, BBA
    ok = True
    cnt = hyp = both_mono = 0
    for A in product(grid, repeat=3):
        for B in product(grid, repeat=3):
            F = tuple((a + b) / 2 for a, b in zip(A, B))
            val = {l: T(*[A[i] if l[i] == "A" else B[i] for i in range(3)]) for l in labels}
            ok &= sum(val[l] for l in even) == 4 * T(*F) == sum(val[l] for l in odd)
            cnt += 1
            if T(*F) > 0:
                hyp += 1
                mixed = [val[l] for l in labels if len(set(l)) == 2]
                ok &= max(mixed) > 0
                if val[("A",) * 3] > 0 and val[("B",) * 3] > 0:
                    both_mono += 1
    report("A2 mixed-choice identity and lemma, Fractions, grid 1/4", ok, f"{cnt} pairs, {hyp} with T(F)>0, {both_mono} with both monochromatic >0")

    # finer grid, integers: step 1/8, 9^6 pairs, vectorised
    D = 8
    g = np.arange(D + 1, dtype=np.int64)
    A1, A2, A3, B1, B2, B3 = np.meshgrid(g, g, g, g, g, g, indexing="ij")

    def Ti(a, b, c, d):       # 2 d^2 T at a/d, b/d, c/d
        return 2 * (a * b + b * c + c * a) - d * (a + b + c)
    TF = Ti(A1 + B1, A2 + B2, A3 + B3, 2 * D)                   # = 8 D^2 T(F)
    ch = [(A1, B1), (A2, B2), (A3, B3)]
    vals = {}
    for l in product((0, 1), repeat=3):
        vals[l] = Ti(ch[0][l[0]], ch[1][l[1]], ch[2][l[2]], D)   # 2 D^2 T
    ev = sum(vals[l] for l in vals if sum(l) % 2 == 0)
    od = sum(vals[l] for l in vals if sum(l) % 2 == 1)
    ok = bool(np.all(ev == TF) and np.all(od == TF))             # 4*(2D^2 T(F)) = 8 D^2 T(F)
    mixed_max = np.maximum.reduce([vals[l] for l in vals if 0 < sum(l) < 3])
    ok &= bool(np.all((TF <= 0) | (mixed_max > 0)))
    report("A3 mixed-choice identity and lemma, integers, grid 1/8", ok, f"{TF.size} pairs, {int((TF > 0).sum())} with T(F)>0")


# ---------------------------------------------------------------- helpers
def units(m):
    return [x for x in range(m) if gcd(x, m) == 1]


def good_targets_batch(V, m, U, D):
    """V: (N, len(U)) integer array of values v=D*f on the units U.  Returns bool (N, m)."""
    N = V.shape[0]
    good = np.zeros((N, m), dtype=bool)
    pos = V > 0
    k = len(U)
    for i in range(k):
        for j in range(i, k):
            pij = pos[:, i] & pos[:, j]
            sij = V[:, i] + V[:, j]
            for l in range(j, k):
                t = (U[i] + U[j] + U[l]) % m
                good[:, t] |= pij & pos[:, l] & (2 * (sij + V[:, l]) > 3 * D)
    return good


def check_L(good, m):
    """Statement L: class 0 mod 3 all good and (class 1 all good or class 2 all good)."""
    cls = [[t for t in range(m) if t % 3 == r] for r in range(3)]
    c0 = good[:, cls[0]].all(axis=1)
    c1 = good[:, cls[1]].all(axis=1)
    c2 = good[:, cls[2]].all(axis=1)
    return c0 & (c1 | c2), c1 & c2


# ---------------------------------------------------------------- B
def part_B():
    m, D = 15, 4
    U = units(m)
    V = np.array(list(product(range(D + 1), repeat=len(U))), dtype=np.int16)
    keep = 2 * V.sum(axis=1) > D * len(U)                     # mean > 1/2
    V = V[keep]
    good = good_targets_batch(V, m, U, D)
    okL, both = check_L(good, m)
    report("B  Statement L on U(15), all step functions with values in {0,1/4,1/2,3/4,1}, mean>1/2",
           bool(okL.all()), f"{len(V)} functions; {int((~both).sum())} have a bad nonzero class (so one class only is sharp)")
    # two-target form: any two targets with different residues mod 3 contain a good one
    ok = True
    for t1 in range(m):
        for t2 in range(m):
            if (t1 - t2) % 3:
                ok &= bool((good[:, t1] | good[:, t2]).all())
    report("B' two targets of different residue mod 3: one is good (all 150 ordered pairs)", ok)
    # sharpness controls: mean exactly 1/2 constant; (1, 1/4) weight at mean 5/8
    Vc = np.full((1, len(U)), 2, dtype=np.int16)
    report("B'' control: f=1/2 has no good target", not good_targets_batch(Vc, m, U, D).any())
    Vs = np.array([[4 if u % 3 == 1 else 1 for u in U]], dtype=np.int16)
    gs = good_targets_batch(Vs, m, U, D)[0]
    report("B'' control: f=(1 on class 1, 1/4 on class 2), mean 5/8: class 2 entirely bad, classes 0,1 good",
           all(gs[t] == (t % 3 != 2) for t in range(m)))


# ---------------------------------------------------------------- C
def part_C():
    D, n = 20, 6
    seqs = np.array(list(combinations_with_replacement(range(D, -1, -1), n)), dtype=np.int64)  # nonincreasing
    hyp = 2 * seqs.sum(axis=1) > D * n
    S = seqs[hyp]
    found = np.zeros(len(S), dtype=bool)
    ntr = 0
    for i, j, k in combinations_with_replacement(range(n), 3):
        if i + j + k >= n:
            ntr += 1
            a, b, c = S[:, i], S[:, j], S[:, k]
            found |= 2 * (a * b + b * c + c * a) - D * (a + b + c) > 0
    report("C  Alsetri Lemma 2.1, n=6 (contrapositive), all nonincreasing sequences on grid 1/20",
           bool(found.all()), f"{len(S)} sequences with mean>1/2, {ntr} rank triples")
    # the hypothesis i+j+k >= n is needed: with only i+j+k >= n+1 the lemma fails somewhere on this grid?
    found2 = np.zeros(len(S), dtype=bool)
    for i, j, k in combinations_with_replacement(range(n), 3):
        if i + j + k >= n + 1:
            a, b, c = S[:, i], S[:, j], S[:, k]
            found2 |= 2 * (a * b + b * c + c * a) - D * (a + b + c) > 0
    report("C' control: rank condition i+j+k>=7 would NOT suffice (so 6 is the right threshold)", bool((~found2).any()),
           f"{int((~found2).sum())} sequences fail with >=7")


# ---------------------------------------------------------------- D
def part_D(rng):
    D, n, N = 60, 10, 400000
    def rand_sorted(shift):
        base = rng.integers(0, D + 1, size=(N, n))
        base = np.clip(base + shift, 0, D)
        return -np.sort(-base, axis=1)
    tot = 0
    ok = True
    for shift in (0, 3, 6, 10):
        a, b, c = rand_sorted(shift), rand_sorted(shift), rand_sorted(shift)
        # near-critical extra family: two-level sequences
        A, B, C = a.sum(1), b.sum(1), c.sum(1)                 # means * n
        hyp = 2 * (A * B + B * C + C * A) - D * n * (A + B + C) > 0
        a, b, c = a[hyp], b[hyp], c[hyp]
        found = np.zeros(len(a), dtype=bool)
        for i in range(n):
            for j in range(n):
                for k in range(max(0, n - i - j), n):
                    x, y, z = a[:, i], b[:, j], c[:, k]
                    found |= 2 * (x * y + y * z + z * x) - D * (x + y + z) > 0
        tot += len(a)
        ok &= bool(found.all())
    report("D  Alsetri Lemma 2.2, n=10 (contrapositive), random sorted triples on grid 1/60", ok, f"{tot} triples with T(A,B,C)>0")


# ---------------------------------------------------------------- E
def prop32_check(H, D):
    """H: (N,3,4) values D*h_c on U(5)={1,2,3,4}.  Returns (hyp, concl) boolean arrays."""
    Fm = H.sum(axis=2)                                         # 4*D*mean
    hyp = 2 * (Fm[:, 0] * Fm[:, 1] + Fm[:, 1] * Fm[:, 2] + Fm[:, 2] * Fm[:, 0]) - 4 * D * Fm.sum(axis=1) > 0
    good = np.zeros((H.shape[0], 5), dtype=bool)
    for s1, s2, s3 in product(range(4), repeat=3):
        t = (s1 + s2 + s3 + 3) % 5
        x, y, z = H[:, 0, s1], H[:, 1, s2], H[:, 2, s3]
        good[:, t] |= (x > 0) & (y > 0) & (z > 0) & (2 * (x + y + z) > 3 * D)
    return hyp, good.all(axis=1)


def part_E(rng):
    D = 2
    H = np.array(list(product(range(D + 1), repeat=12)), dtype=np.int64).reshape(-1, 3, 4)
    hyp, concl = prop32_check(H, D)
    report("E  Alsetri Prop 3.2 (U(5) form), all triples of functions with values in {0,1/2,1}",
           bool(concl[hyp].all()), f"{int(hyp.sum())} triples with T(means)>0 out of {len(H)}")
    D = 8
    ok = True
    tot = 0
    for shift in (0, 1, 2):
        H = np.clip(rng.integers(0, D + 1, size=(600000, 3, 4)) + shift, 0, D)
        hyp, concl = prop32_check(H, D)
        tot += int(hyp.sum())
        ok &= bool(concl[hyp].all())
    report("E' Alsetri Prop 3.2 (U(5) form), random values on grid 1/8", ok, f"{tot} triples with T(means)>0")
    # identity 16 T(a,b,c) = F1F2+F2F3+F3F1 - 2(F1+F2+F3) with F=4*mean
    ok = all(16 * T(a, b, c) == (4*a)*(4*b) + (4*b)*(4*c) + (4*c)*(4*a) - 2 * (4*a + 4*b + 4*c)
             for a, b, c in product([Fr(i, 7) for i in range(8)], repeat=3))
    report("E'' identity 16T(a,b,c) = F1F2+F2F3+F3F1-2(F1+F2+F3), F_i = 4*mean (Fractions)", ok)


# ---------------------------------------------------------------- F
def adversarial(m, U, D, rng, N):
    """Random functions with mean just above 1/2, plus structured ones."""
    k = len(U)
    out = []
    # (a) uniform random then shifted so that the mean is barely above 1/2
    V = rng.integers(0, D + 1, size=(N, k))
    for row in V:
        s = int(row.sum())
        target = D * k // 2 + 1
        idx = rng.permutation(k)
        p = 0
        while s > target:                       # lower entries until barely above half
            i = idx[p % k]; p += 1
            dec = min(int(row[i]), s - target, int(rng.integers(1, D + 1)))
            row[i] -= dec; s -= dec
        while s < target:
            i = idx[p % k]; p += 1
            inc = min(D - int(row[i]), target - s, int(rng.integers(1, D + 1)))
            row[i] += inc; s += inc
    out.append(V)
    # (b) indicators of random subsets of size k/2+1
    W = np.zeros((N, k), dtype=np.int64)
    for row in W:
        row[rng.choice(k, size=k // 2 + 1, replace=False)] = D
    out.append(W)
    # (c) functions of the residues mod 3 and one further prime, barely above half
    primes = [p for p in (5, 7, 11) if m % p == 0]
    S = []
    for p in primes:
        for _ in range(N // 4):
            tab = rng.integers(0, D + 1, size=(3, p))
            row = np.array([tab[u % 3, u % p] for u in U])
            if 2 * row.sum() <= D * k:
                row = D - row
            if 2 * row.sum() > D * k:
                S.append(row)
    # (d) the sharp family: 1 on one class mod 3, eps on the other
    for eps in (1, 2, D // 4, D // 4 + 1):
        S.append(np.array([D if u % 3 == 1 else eps for u in U]))
        S.append(np.array([D if u % 3 == 2 else eps for u in U]))
    # (e) half everywhere plus one bump
    for i in range(min(k, 12)):
        row = np.full(k, D // 2); row[i] += 1
        S.append(row)
    out.append(np.array(S, dtype=np.int64))
    V = np.concatenate(out)
    assert np.all(2 * V.sum(axis=1) > D * k)
    return V


def part_F(rng):
    for m, D, N in ((21, 12, 4000), (105, 12, 600)):
        U = units(m)
        V = adversarial(m, U, D, rng, N)
        good = good_targets_batch(V, m, U, D)
        okL, both = check_L(good, m)
        report(f"F  Statement L on U({m}), random/adversarial functions on grid 1/{D}", bool(okL.all()),
               f"{len(V)} functions, {int((~both).sum())} with a bad nonzero class")


# ---------------------------------------------------------------- G
def part_G(rnd):
    """Follow the proof on m = 3*5*7*11 with Fractions and verify the triple it outputs."""
    m = 1155
    U = units(m)

    def cond_avg(f, modulus, residue):
        xs = [u for u in U if u % modulus == residue]
        return sum(f[u] for u in xs) / len(xs)

    def find_ranks(lists):
        n = len(lists[0])
        for i, j, k in product(range(n), repeat=3):
            if i + j + k >= n and T(lists[0][i][0], lists[1][j][0], lists[2][k][0]) > 0:
                return i, j, k
        return None

    def match(lists, ranks, p, t):
        sets = [[r for v, r in lst if v >= lst[rk][0]] for lst, rk in zip(lists, ranks)]
        for r1 in sets[0]:
            for r2 in sets[1]:
                r3 = (t - r1 - r2) % p
                if r3 in sets[2]:
                    return r1, r2, r3
        return None

    def crt(pairs):                     # pairs (residue, modulus), pairwise coprime
        x, M = 0, 1
        for r, q in pairs:
            while x % q != r % q:
                x += M
            M *= q
        return x % M

    def run(f):
        # lists at 7 for the two labels mod 3
        lst = {}
        for lab in (1, 2):
            lst[lab] = sorted(((cond_avg(f, 21, crt([(lab, 3), (s, 7)])), s) for s in range(1, 7)), reverse=True)
        mean = {lab: sum(v for v, _ in lst[lab]) / 6 for lab in (1, 2)}
        plans = {}
        # class 0: larger-mean list three times
        big = 1 if mean[1] >= mean[2] else 2
        rk = find_ranks([lst[big]] * 3)
        if rk is None:
            return "Lemma 2.1 failed (class 0)"
        plans[0] = ((big, big, big), rk)
        # nonzero class: midpoint list, then mixed choice
        mid = [((lst[1][i][0] + lst[2][i][0]) / 2, i) for i in range(6)]
        if any(mid[i][0] < mid[i + 1][0] for i in range(5)):
            return "midpoint list not decreasing"
        rk = find_ranks([mid] * 3)
        if rk is None:
            return "Lemma 2.1 failed (midpoint)"
        chosen = None
        for labs in product((1, 2), repeat=3):
            if len(set(labs)) == 2 and T(*[lst[l][r][0] for l, r in zip(labs, rk)]) > 0:
                chosen = labs
                break
        if chosen is None:
            return "mixed choice failed"
        j0 = sum(chosen) % 3
        if j0 not in (1, 2):
            return "label sum not a nonzero class"
        plans[j0] = (chosen, rk)
        nchecked = 0
        for t in range(m):
            if t % 3 not in plans:
                continue
            labs, rk = plans[t % 3]
            s = match([lst[l] for l in labs], rk, 7, t % 7)
            if s is None:
                return f"Cauchy-Davenport match failed at 7, t={t}"
            res21 = [crt([(l, 3), (si, 7)]) for l, si in zip(labs, s)]
            w = [cond_avg(f, 21, r) for r in res21]
            if not T(*w) > 0:
                return "T not positive after 7"
            l11 = [sorted(((cond_avg(f, 231, crt([(r, 21), (s2, 11)])), s2) for s2 in range(1, 11)), reverse=True)
                   for r in res21]
            rk11 = find_ranks(l11)
            if rk11 is None:
                return "Lemma 2.2 failed at 11"
            s11 = match(l11, rk11, 11, t % 11)
            if s11 is None:
                return "Cauchy-Davenport match failed at 11"
            res231 = [crt([(r, 21), (s2, 11)]) for r, s2 in zip(res21, s11)]
            w = [cond_avg(f, 231, r) for r in res231]
            if not T(*w) > 0:
                return "T not positive after 11"
            done = None
            for s5 in product(range(1, 5), repeat=3):
                if sum(s5) % 5 == t % 5:
                    xs = [crt([(r, 231), (q, 5)]) for r, q in zip(res231, s5)]
                    vals = [f[x] for x in xs]
                    if min(vals) > 0 and sum(vals) > Fr(3, 2):
                        done = xs
                        break
            if done is None:
                return f"Prop 3.2 step failed at 5, t={t}"
            if sum(done) % m != t or any(gcd(x, m) != 1 for x in done):
                return "assembled triple wrong"
            nchecked += 1
        return nchecked

    D = 12
    ok = True
    total = 0
    fams = []
    for trial in range(4):
        f = {u: Fr(rnd.randint(0, D), D) for u in U}
        # push mean to barely above 1/2
        us = U[:]; rnd.shuffle(us)
        tgt = Fr(len(U), 2) + Fr(1, D)
        s = sum(f.values()); p = 0
        while s > tgt:
            u = us[p % len(us)]; p += 1
            dec = min(f[u], s - tgt); f[u] -= dec; s -= dec
        while s < tgt:
            u = us[p % len(us)]; p += 1
            inc = min(1 - f[u], tgt - s); f[u] += inc; s += inc
        fams.append(f)
    fams.append({u: (Fr(1) if u % 3 == 1 else Fr(1, 50)) for u in U})            # sharp family
    fams.append({u: (Fr(1) if (u % 3 == 2) == (u % 7 < 4) else Fr(1, 40)) for u in U})  # label ranking differs by residue mod 7
    fams.append({u: Fr(1, 2) + (Fr(1, 100) if u % 5 == 1 else 0) for u in U})     # almost constant
    for f in fams:
        assert sum(f.values()) > Fr(len(U), 2)
        r = run(f)
        if isinstance(r, str):
            ok = False
            print("   G failure:", r)
        else:
            total += r
    report("G  constructive replay of the proof on U(1155) (Fractions): 3 -> 7 -> 11 -> 5", ok,
           f"{len(fams)} functions, {total} targets served (770 per function = classes 0 and j0)")


# ---------------------------------------------------------------- H
def part_H(rng):
    """RATE_LIMITS section 2: m odd, mean f > 1/2 => some unit b has f(b)f(-2b)>0 and 2f(b)+f(-2b)>3/2."""
    ok = True
    tot = 0
    for m, D, mode in ((15, 4, "all"), (21, 6, "rand"), (35, 6, "rand"), (105, 12, "rand")):
        U = units(m)
        idx = {u: i for i, u in enumerate(U)}
        if mode == "all":
            V = np.array(list(product(range(D + 1), repeat=len(U))), dtype=np.int64)
            V = V[2 * V.sum(axis=1) > D * len(U)]
        else:
            V = adversarial(m, U, D, rng, 20000) if m % 3 == 0 else None
            if V is None:
                V = rng.integers(0, D + 1, size=(200000, len(U)))
                V = V[2 * V.sum(axis=1) > D * len(U)]
        found = np.zeros(len(V), dtype=bool)
        for b in U:
            x, y = V[:, idx[b]], V[:, idx[(-2 * b) % m]]
            found |= (x > 0) & (y > 0) & (2 * (2 * x + y) > 3 * D)
        ok &= bool(found.all())
        tot += len(V)
    report("H  cycle lemma of RATE_LIMITS section 2 (triple (b,b,-2b), target 0 mod m)", ok, f"{tot} functions on U(15) exhaustive, U(21), U(35), U(105)")


def main():
    print(f"local_two_target.py  seed={SEED}  numpy={np.__version__}")
    rng = np.random.default_rng(SEED)
    rnd = random.Random(SEED)
    part_A()
    part_B()
    part_C()
    part_D(rng)
    part_E(rng)
    part_F(rng)
    part_G(rnd)
    part_H(rng)
    if FAILS:
        print("FAIL:", "; ".join(FAILS))
        sys.exit(1)
    print("PASS")


if __name__ == "__main__":
    main()
