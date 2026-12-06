"""Finite replay of the fixed 3/10 construction and of its 13/40 repair (BITANGENT_SPLIT.md, section 3).

For an even d = 2 mod 3 the omitted primes of the fixed exponent E_0 are
   O_0 = {q = 1 mod 3, q > d/5} u {q = 2 mod 3, q > 2d/5}   (q <= d prime, q != 3),
minus the corrections: a size d, d-2, d-3, d-4 that is itself prime, and one prime (here: the larger)
of every representation of an even size as a sum of two primes of O_0.
All prime powers q^a <= d with a >= 2 and the primes 2, 3 divide E_0, so a part <= d fails to divide
E_0 exactly when an omitted prime divides it, and a failing partition of a size exists exactly when the
size is a sum of omitted primes (repetitions allowed).  The script checks, for every d in the test set:

  (C1) sums of omitted primes of E_0 never equal d, d-2, d-3;
  (C2) every representation of d-4 as a sum of omitted primes of E_0 uses exactly four primes, all = 1 mod 3
       and all in (d/5, 2d/5)   [the "four cheap primes" obstruction];
  (C3) after also including every prime = 1 mod 3 up to d/4 (the repair), no size is a sum of omitted primes;
  (C4) reports log-costs/d of E_0, of the repair, and whether a four-cheap representation exists.
Test set: all even d = 2 mod 3 in [50, 400], and d = 2p for all primes p = 1 mod 3, 200 < p <= 1500.
Exact integer arithmetic for C1-C3 (C4 prints floating logs for information only).
Prints PASS/FAIL, exits non-zero on failure.
"""
import sys
from math import isqrt, log


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    return [i for i in range(n + 1) if sieve[i]]


PR = primes_upto(4000)
PRSET = set(PR)


def omitted_sets(d):
    sizes = (d, d - 2, d - 3, d - 4)
    O = set()
    for q in PR:
        if q > d:
            break
        if q in (2, 3):
            continue
        if (q % 3 == 1 and 5 * q > d) or (q % 3 == 2 and 5 * q > 2 * d):
            O.add(q)
    for s in sizes:
        O.discard(s)                       # singleton corrections
    binary = 0
    for s in (d, d - 2, d - 4):            # binary corrections for the even sizes
        for q in sorted(O):
            if 2 * q > s:
                break
            if q in O and (s - q) in O:
                O.discard(s - q)
                binary += 1
    repaired = {q for q in O if not (q % 3 == 1 and 4 * q <= d)}
    return O, repaired, binary


def representations(target, O, max_terms=6):
    """All multisets of elements of O with the given sum (at most max_terms terms)."""
    Os = sorted(O)
    out = []

    def rec(rem, start, cur):
        if rem == 0:
            out.append(tuple(cur))
            return
        if len(cur) == max_terms:
            return
        for idx in range(start, len(Os)):
            q = Os[idx]
            if q > rem:
                break
            cur.append(q)
            rec(rem - q, idx, cur)
            cur.pop()

    rec(target, 0, [])
    return out


def check(d, verbose):
    O, Rp, binary = omitted_sets(d)
    assert all(5 * q > d for q in O)       # so at most four terms fit below d... (five exceed d)
    good = True
    for s in (d, d - 2, d - 3):
        good &= representations(s, O) == []
    reps = representations(d - 4, O)
    for r in reps:
        good &= len(r) == 4 and all(q % 3 == 1 and 5 * q > d and 5 * q < 2 * d for q in r)
    for s in (d, d - 2, d - 3, d - 4):
        good &= representations(s, Rp) == []
    if verbose:
        incl0 = sum(log(q) for q in PR if q <= d and q not in O)
        incl1 = sum(log(q) for q in PR if q <= d and q not in Rp)
        print(f"d={d:5d}: |O_0|={len(O):3d}, binary corrections {binary:3d}, four-cheap representations of d-4: "
              f"{len(reps):6d}, prime log-mass/d of E_0 {incl0 / d:.4f}, of the repair {incl1 / d:.4f}")
    return good, len(reps)


if __name__ == "__main__":
    ok = True
    n1 = 0
    for d in range(50, 401, 2):
        if d % 3 == 2:
            g, _ = check(d, d in (62, 284, 398))
            ok &= g
            n1 += 1
    n2 = 0
    with_obstruction = 0
    for p in PR:
        if 200 < p <= 1500 and p % 3 == 1:
            g, nrep = check(2 * p, p in (211, 499, 997, 1499))
            ok &= g
            n2 += 1
            with_obstruction += nrep > 0
    print(f"tested {n1} even d = 2 mod 3 in [50,400] and {n2} degrees d = 2p (p = 1 mod 3, 200 < p <= 1500); "
          f"{with_obstruction} of the latter have a four-cheap representation of d-4")
    if not ok:
        print("FAIL")
        sys.exit(1)
    print("PASS (C1-C3 for every tested d)")
