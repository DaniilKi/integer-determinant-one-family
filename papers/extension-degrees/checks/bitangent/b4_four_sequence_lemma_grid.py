"""Exhaustive grid test of the four-sequence lemma L(n) used for the local four-prime step.

L(n) (proved by hand in NOTES.md, section 5, for all n >= 3): let a_1..a_4 be non-increasing sequences
of length n with values in [0,1] and a_j(0) > 0, total sum S, and let lambda >= 2 with S > lambda*n.
Then there are indices i_1..i_4 in [0,n-1] with i_1+..+i_4 >= n, all a_j(i_j) > 0 and
a_1(i_1)+..+a_4(i_4) > lambda.
Equivalent form tested here: if S > 2n then  n * max{sum a_j(i_j) : valid positive tuples} >= S.

The test enumerates ALL quadruples of sequences with values in {0,1/m,..,1} (integers 0..m after
scaling) through pair profiles: for a pair (a,b), prof[t] = max{a(i)+b(j): i+j >= t, a(i),b(j) > 0}.
The best tuple of a quadruple is max_t prof_ab[t] + prof_cd[n-t].
Expected: no counterexample for n >= 3; a counterexample for n = 2 (the mod-3 obstruction, e.g.
(1,1),(1,0),(1,0),(1,0)), which is why modulus 3 must be excluded.
This is a finite sanity check of the hand proof, not a proof.  Prints PASS/FAIL, exits non-zero on failure.
"""
import sys
from itertools import combinations_with_replacement
import numpy as np

CASES = [(3, 12), (4, 6), (5, 4), (6, 4), (8, 2)]
NEG = -10 ** 6


def sequences(n, m):
    out = []
    for comb in combinations_with_replacement(range(m, -1, -1), n):
        if comb[0] > 0:
            out.append(comb)          # non-increasing
    return out


def pair_profiles(n, m):
    seqs = sequences(n, m)
    best = {}
    for x in range(len(seqs)):
        a = seqs[x]
        for yv in range(x, len(seqs)):
            b = seqs[yv]
            prof = [NEG] * (n + 1)
            for i in range(n):
                if a[i] == 0:
                    break
                for j in range(n):
                    if b[j] == 0:
                        break
                    v = a[i] + b[j]
                    t = min(i + j, n)
                    if v > prof[t]:
                        prof[t] = v
            for t in range(n - 1, -1, -1):          # i+j >= t
                if prof[t + 1] > prof[t]:
                    prof[t] = prof[t + 1]
            key = tuple(prof)
            s = sum(a) + sum(b)
            if s > best.get(key, -1):
                best[key] = s
    return len(seqs), best


def worst_case(n, m):
    nseq, best = pair_profiles(n, m)
    P = np.array(list(best.keys()), dtype=np.int64)          # K x (n+1)
    S = np.array(list(best.values()), dtype=np.int64)
    Prev = P[:, ::-1]                                         # prof[n-t]
    K = len(S)
    violations = 0
    example = None
    chunk = max(1, 2_000_000 // (K * (n + 1)))
    for lo in range(0, K, chunk):
        hi = min(K, lo + chunk)
        V = (P[lo:hi, None, :] + Prev[None, :, :]).max(axis=2)      # (hi-lo) x K
        tot = S[lo:hi, None] + S[None, :]
        bad = (tot > 2 * n * m) & (n * V < tot)
        if bad.any():
            violations += int(bad.sum())
            if example is None:
                r, c = np.argwhere(bad)[0]
                example = (P[lo + r].tolist(), int(S[lo + r]), P[c].tolist(), int(S[c]))
    return nseq, K, violations, example


if __name__ == "__main__":
    ok = True
    nseq, K, viol, ex = worst_case(2, 6)
    print(f"n=2 m=6: {nseq} sequences, {K} pair profiles, violations {viol} (expected > 0; example {ex})")
    ok &= viol > 0
    for n, m in CASES:
        nseq, K, viol, ex = worst_case(n, m)
        print(f"n={n} m={m}: {nseq} sequences, {K} pair profiles, violations {viol}" + (f" example {ex}" if ex else ""))
        ok &= viol == 0
    if not ok:
        print("FAIL")
        sys.exit(1)
    print("PASS: no counterexample to L(n) on the grids for n = 3,4,5,6,8; the n = 2 failure is reproduced")
