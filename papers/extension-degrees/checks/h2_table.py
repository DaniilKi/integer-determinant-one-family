"""Independent computation of the table of divisibility-minimal admissible degrees (Theorem 6 of
"Extension degrees ...") and its extension beyond d = 14.

Method (different from checks/extcommon.py, which builds antichains by repeated lcm):
  * every divisibility-minimal admissible degree divides lcm(1..d); enumerate ALL divisors E of lcm(1..d);
  * SUFF(d) = minimal E (for divisibility) such that no partition of any n in N(d) = {d, d-2, d-3, d-4}, n >= 1,
    is missed by E (Boolean subset-sum test over the non-divisors of E);
  * NEC(d)  = minimal E such that no partition of d or d-2 is missed and (d-3) | E, (d-4) | E;
  * WIT(d)  = minimal E such that every explicitly witnessed profile has a part dividing E.
  Sufficiency of SUFF(d) is Proposition 3.  Necessity is proved by WIT(d) = SUFF(d): the witnesses are explicit
  targets (q, L, M) over good prime fields, their profiles recomputed here by own distinct-degree splitting
  AND by flint's factoriser.
Part 1: d = 3..14 against the published witnesses.tsv (path given as argument) and the paper's table.
Part 2: d = 15..DMAX: SUFF, NEC, and a fresh witness search (cusp target with profile (d-3), bitangent target
        with profile (d-4), random targets) until WIT(d) = SUFF(d); writes h2_witnesses_ext.tsv.
Usage: python -X utf8 h2_table.py <published witnesses.tsv> [DMAX]
Prints PASS/FAIL; exit 1 on failure.
"""
import sys, random, time
from math import gcd
from flint import nmod_poly
from h1_law_bruteforce import simple_profile

fails = []
TABLE = {3: [3], 4: [4], 5: [30], 6: [12], 7: [420], 8: [120], 9: [630], 10: [840], 11: [5544], 12: [360],
         13: [25740, 90090], 14: [4620]}


def check(cond, msg):
    if not cond:
        fails.append(msg)
        print('FAIL:', msg, flush=True)


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def lcm_upto(d):
    L = 1
    for j in range(2, d + 1):
        L = L * j // gcd(L, j)
    return L


def divisors(n):
    ds = [1]
    m, p = n, 2
    while m > 1:
        if m % p == 0:
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            ds = [x * p**i for x in ds for i in range(e + 1)]
        p += 1
    return sorted(ds)


def misses(E, n):
    """True iff some partition of n has no part dividing E."""
    if n <= 0:
        return False
    nd = [j for j in range(2, n + 1) if E % j]
    reach = [True] + [False] * n
    for t in range(1, n + 1):
        reach[t] = any(j <= t and reach[t - j] for j in nd)
    return reach[n]


def minimal(S):
    out = []
    for x in sorted(S):
        if not any(x % y == 0 for y in out):
            out.append(x)
    return out


def suff(d, divs):
    sizes = [n for n in (d, d - 2, d - 3, d - 4) if n >= 1]
    return minimal(E for E in divs if not any(misses(E, n) for n in sizes))


def nec(d, divs):
    return minimal(E for E in divs if not misses(E, d) and not misses(E, d - 2)
                   and all(E % n == 0 for n in (d - 3, d - 4) if n >= 1))


def wit(profiles, divs):
    return minimal(E for E in divs if all(any(E % h == 0 for h in pr) for pr in profiles))


def coeffs_of(d, L, M, q):
    return [M % q, (-L) % q, q - 1] + [0] * (d - 3) + [1]


def profile_both(d, L, M, q):
    cf = coeffs_of(d, L, M, q)
    mine = simple_profile(cf, q)
    _, facs = nmod_poly(cf, q).factor()
    lib = tuple(sorted(g.degree() for g, mu in facs if mu == 1))
    check(mine == lib, f'own splitting and flint factor disagree d={d} q={q} L={L} M={M}: {mine} {lib}')
    return mine


def good(d, q):
    return is_prime(q) and (d - 1) % q and (d - 2) % q


# ------------------------------------------------------------------ part 1
def part1(path):
    rows = [l.split('\t') for l in open(path).read().strip().split('\n')[1:]]
    by_d = {}
    for d, q, L, M, pr in rows:
        d, q, L, M = int(d), int(q), int(L), int(M)
        pr = tuple(sorted(int(x) for x in pr.split(',')))
        check(good(d, q), f'bad field in witness row d={d} q={q}')
        got = profile_both(d, L, M, q)
        check(got == pr, f'witness row d={d} q={q} L={L} M={M}: recomputed {got}, file {pr}')
        by_d.setdefault(d, []).append(got)
    for d in range(3, 15):
        divs = divisors(lcm_upto(d))
        S, N_, W = suff(d, divs), nec(d, divs), wit(by_d.get(d, []), divs)
        check(S == TABLE[d], f'd={d}: SUFF {S} differs from the table {TABLE[d]}')
        check(N_ == S, f'd={d}: NEC {N_} != SUFF {S}')
        check(W == S, f'd={d}: witnesses give {W}, not {S}')
        print(f'part 1 d={d}: SUFF = NEC = WIT = {S}; {len(by_d.get(d, []))} witness rows', flush=True)
    print(f'part 1: {len(rows)} witness rows re-verified', flush=True)


# ------------------------------------------------------------------ part 2
def tangent_target(d, a, q):
    return (d * pow(a, d - 1, q) - 2 * a) % q, ((d - 1) * pow(a, d, q) - a * a) % q


def cusp_witness(d, qmax):
    for q in range(d + 2, qmax):
        if not good(d, q) or d % q == 0:
            continue
        rhs = 2 * pow(d * (d - 1), -1, q) % q
        for a in range(1, q):
            if pow(a, d - 2, q) == rhs:
                L, M = tangent_target(d, a, q)
                if profile_both(d, L, M, q) == (d - 3,):
                    return q, L, M
    return None


def bitangent_witness(d, qmax):
    for q in range(d + 2, qmax):
        if not good(d, q) or d % q == 0:
            continue
        for s in range(2, q - 1):
            if ((d - 2) * pow(s, d, q) - d * pow(s, d - 1, q) + d * s - (d - 2)) % q:
                continue
            den = d * (pow(s, d - 1, q) - 1) % q
            if den == 0:
                continue
            rhs = 2 * (s - 1) * pow(den, -1, q) % q
            for a in range(1, q):
                if pow(a, d - 2, q) == rhs:
                    L, M = tangent_target(d, a, q)
                    L2, M2 = tangent_target(d, s * a % q, q)
                    if (L, M) == (L2, M2) and profile_both(d, L, M, q) == (d - 4,):
                        return q, L, M
    return None


def scan_special(d, seen, qmax_cusp, qmax_bit):
    """all profiles of cusp targets over F_q (q < qmax_cusp, unique (d-2)-th root when gcd(d-2, q-1) = 1,
    all roots by search when q < 2500) and of bitangent targets with both contacts in F_q (q < qmax_bit)."""
    for q in range(d + 2, qmax_cusp):
        if not good(d, q) or d % q == 0:
            continue
        rhs = 2 * pow(d * (d - 1), -1, q) % q
        if gcd(d - 2, q - 1) == 1:
            As = [pow(rhs, pow(d - 2, -1, q - 1), q)]
        elif q < 2500:
            As = [a for a in range(1, q) if pow(a, d - 2, q) == rhs]
        else:
            As = []
        for a in As:
            assert pow(a, d - 2, q) == rhs
            L, M = tangent_target(d, a, q)
            pr = simple_profile(coeffs_of(d, L, M, q), q)
            if pr and sum(pr) == d - 3 and pr not in seen:
                seen[pr] = (q, L, M)
    for q in range(d + 2, qmax_bit):
        if not good(d, q) or d % q == 0:
            continue
        for s in range(2, q - 1):
            if ((d - 2) * pow(s, d, q) - d * pow(s, d - 1, q) + d * s - (d - 2)) % q:
                continue
            den = d * (pow(s, d - 1, q) - 1) % q
            if den == 0:
                continue
            rhs = 2 * (s - 1) * pow(den, -1, q) % q
            for a in range(1, q):
                if pow(a, d - 2, q) == rhs:
                    L, M = tangent_target(d, a, q)
                    if (L, M) != tangent_target(d, s * a % q, q):
                        continue
                    pr = simple_profile(coeffs_of(d, L, M, q), q)
                    if pr and sum(pr) == d - 4 and pr not in seen:
                        seen[pr] = (q, L, M)


def part2(dmax, out_rows):
    rnd = random.Random(20261206)
    for d in range(15, dmax + 1):
        t0 = time.time()
        divs = divisors(lcm_upto(d))
        S, N_ = suff(d, divs), nec(d, divs)
        seen = {}
        if N_ != S:
            print(f'part 2 d={d}: SUFF {S} != NEC {N_}: scanning cusp and bitangent targets for further profiles',
                  flush=True)
            scan_special(d, seen, 12000, 1200)
        for w in (cusp_witness(d, 3000), bitangent_witness(d, 3000)):
            if w:
                q, L, M = w
                seen[profile_both(d, L, M, q)] = (q, L, M)
        primes = [q for q in range(d + 2, 1500) if good(d, q)]
        found = False
        for rounds in range(400):
            q = rnd.choice(primes)
            for _ in range(3000):
                L, M = rnd.randrange(q), rnd.randrange(q)
                pr = simple_profile(coeffs_of(d, L, M, q), q)
                if pr and pr not in seen:
                    seen[pr] = (q, L, M)
            if wit(list(seen), divs) == S:
                found = True
                break
        if not found:
            print(f'part 2 d={d}: SUFF = NEC = {S} but witnesses not found; WIT so far {wit(list(seen), divs)}',
                  flush=True)
            continue
        keep = list(seen)
        for pr in sorted(seen, key=lambda t: (-len(t), t)):
            trial = [x for x in keep if x != pr]
            if wit(trial, divs) == S:
                keep = trial
        for pr in keep:
            q, L, M = seen[pr]
            check(profile_both(d, L, M, q) == pr, 'witness changed')
            out_rows.append((d, q, L, M, pr))
        print(f'part 2 d={d}: SUFF = WIT = {S} (NEC = {N_}), u({d}) = {min(S)}; {len(keep)} witnesses '
              f'{[(seen[pr][0], pr) for pr in keep]}  [{time.time() - t0:.0f}s]', flush=True)


if __name__ == '__main__':
    path = sys.argv[1]
    dmax = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    print('parameters: witnesses file', path, 'DMAX', dmax, flush=True)
    part1(path)
    rows = []
    part2(dmax, rows)
    with open('h2_witnesses_ext.tsv', 'w') as fh:
        fh.write('d\tq\tL\tM\tsimple_factor_degrees\n')
        for d, q, L, M, pr in rows:
            fh.write(f'{d}\t{q}\t{L}\t{M}\t{",".join(map(str, pr))}\n')
    print('wrote', len(rows), 'rows to h2_witnesses_ext.tsv')
    print('PASS' if not fails else 'FAIL', fails[:5])
    sys.exit(1 if fails else 0)
