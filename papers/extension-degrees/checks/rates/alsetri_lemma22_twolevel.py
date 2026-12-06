"""Structured exact test of Alsetri Lemma 2.2 (asymmetric, threshold 1/2) at n = 10 and n = 12, and,
as a control, at n = 6 and n = 8 where the lemma is NOT claimed.

Lists are two-level: r entries equal to hi (ranks 0..r-1), n-r entries equal to lo <= hi, values k/8.
For three such lists with means A,B,C and T(A,B,C) > 0 the lemma asserts ranks i+j+k >= n with
T(a_i,b_j,c_k) > 0.  Exhaustive over all triples of two-level lists (integers, exact).

This is evidence for an imported published lemma, not a proof.  Prints PASS/FAIL; exit 1 on failure
(failure = a counterexample at n = 10 or n = 12).
"""
import sys
import numpy as np

D = 8


def lists(n):
    out = []
    for r in range(1, n):
        for hi in range(D + 1):
            for lo in range(hi):
                out.append((r, hi, lo))
    for v in range(D + 1):
        out.append((n, v, v))
    return np.array(out, dtype=np.int64)


def run(n):
    Ls = lists(n)
    r, hi, lo = Ls[:, 0], Ls[:, 1], Ls[:, 2]
    tot = r * hi + (n - r) * lo                      # n*D*mean
    K = len(Ls)
    # per list and level e (0=hi,1=lo): value and largest rank carrying it
    val = np.stack([hi, lo], axis=1)
    top = np.stack([r - 1, np.full(K, n - 1)], axis=1)
    bad = 0
    nhyp = 0
    S = n * D
    for x in range(K):
        A = tot[x]
        B = tot[:, None]
        C = tot[None, :]
        hyp = 2 * (A * B + B * C + C * A) - S * (A + B + C) > 0
        found = np.zeros((K, K), dtype=bool)
        for e1 in (0, 1):
            for e2 in (0, 1):
                for e3 in (0, 1):
                    a = val[x, e1]
                    b = val[:, e2][:, None]
                    c = val[:, e3][None, :]
                    rk = top[x, e1] + top[:, e2][:, None] + top[:, e3][None, :]
                    found |= (rk >= n) & (2 * (a * b + b * c + c * a) - D * (a + b + c) > 0)
        nhyp += int(hyp.sum())
        bad += int((hyp & ~found).sum())
    return K, nhyp, bad


def main():
    ok = True
    for n in (10, 12):
        K, nhyp, bad = run(n)
        print(f"n={n}: {K} two-level lists, {nhyp} ordered triples with T(A,B,C)>0, counterexamples: {bad}")
        ok &= bad == 0
    for n in (6, 8):
        K, nhyp, bad = run(n)
        print(f"control n={n} (not claimed by Lemma 2.2): {nhyp} triples with hypothesis, counterexamples: {bad}")
    print("PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
