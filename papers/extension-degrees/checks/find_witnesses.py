"""Search explicit finite-field witnesses (q, L, M) for the necessity half of the universal-degree table.
For each d in 5..14: sample targets (L,M) over good prime fields until the antichain of the observed profiles
equals the table value; then prune to a minimal list; write witnesses.tsv  (d, q, L, M, profile).
Uses python-flint for speed; check_witnesses.py re-verifies every row with independent sympy code.
Usage: python -X utf8 find_witnesses.py [dmax]
"""
import sys, random
from flint import nmod_poly
from sympy import primerange
from extcommon import antichain, lcm

TABLE = {3: [3], 4: [4], 5: [30], 6: [12], 7: [420], 8: [120], 9: [630], 10: [840], 11: [5544], 12: [360],
         13: [25740, 90090], 14: [4620]}


def prof_flint(d, L, M, q):
    coeffs = [M % q, (-L) % q, (-1) % q] + [0] * (d - 3) + [1]
    f = nmod_poly(coeffs, q)
    _, facs = f.factor()
    return tuple(sorted(g.degree() for g, e in facs if e == 1))


def search(d, budget_per_prime=20000, seed=1):
    rnd = random.Random(seed)
    primes = [p for p in primerange(d + 2, 4000) if (d - 1) % p and (d - 2) % p]
    rnd.shuffle(primes)
    seen = {}      # frozenset(parts) -> (q,L,M,profile)
    from check_extension_law import find_cusp_witness, find_bitangent_witness
    for w in (find_cusp_witness(d, 600) if d >= 5 else None, find_bitangent_witness(d, 600) if d >= 5 else None):
        if w:
            q, L, M = (w[0], w[-2], w[-1])
            pr = prof_flint(d, L, M, q)
            if pr:
                seen[frozenset(pr)] = (q, L, M, pr)
    tgt = sorted(TABLE[d])
    cnt = 0
    for q in primes:
        n = min(budget_per_prime, q * q)
        for _ in range(n):
            L, M = rnd.randrange(q), rnd.randrange(q)
            pr = prof_flint(d, L, M, q)
            if not pr:
                continue
            key = frozenset(pr)
            if key not in seen:
                seen[key] = (q, L, M, pr)
        cnt += 1
        if cnt % 5 == 0 and antichain(list(seen)) == tgt:
            return seen
        if cnt > 400:
            break
    return None


def prune(d, seen):
    keys = list(seen)
    tgt = sorted(TABLE[d])
    keep = list(keys)
    for k in list(keys):
        trial = [x for x in keep if x != k]
        if antichain(trial) == tgt:
            keep = trial
    return [seen[k] for k in keep]


if __name__ == '__main__':
    dmax = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    rows = []
    for d in range(3, dmax + 1):
        seen = search(d)
        if seen is None:
            print('NOT FOUND', d)
            continue
        w = prune(d, seen)
        print(d, len(seen), '->', len(w), 'witnesses', [x[3] for x in w], flush=True)
        for q, L, M, pr in w:
            rows.append((d, q, L, M, pr))
    with open('witnesses.tsv', 'w') as fh:
        fh.write('d\tq\tL\tM\tsimple_factor_degrees\n')
        for d, q, L, M, pr in rows:
            fh.write(f'{d}\t{q}\t{L}\t{M}\t{",".join(map(str, pr))}\n')
    print('wrote', len(rows), 'rows')
