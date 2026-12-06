"""Re-verify every row of witnesses.tsv with independent SymPy factorisation, and that the antichain of the
witnessed profiles equals the table of universal degrees. Prints PASS/FAIL."""
import sys
from sympy import isprime
from extcommon import Fpoly, profile, antichain
from find_witnesses import TABLE

rows = [l.rstrip('\n').split('\t') for l in open('witnesses.tsv')][1:]
by_d = {}
fails = []
for d, q, L, M, pr in rows:
    d, q, L, M = int(d), int(q), int(L), int(M)
    pr = tuple(int(x) for x in pr.split(','))
    if not isprime(q) or (d - 1) % q == 0 or (d - 2) % q == 0:
        fails.append(('bad prime', d, q))
    got = profile(Fpoly(d, L, M, q), q)
    if got != pr:
        fails.append(('profile', d, q, L, M, got, pr))
    by_d.setdefault(d, []).append(frozenset(pr))
for d, tab in TABLE.items():
    if d not in by_d:
        fails.append(('no rows', d)); continue
    if antichain(by_d[d]) != sorted(tab):
        fails.append(('antichain', d, antichain(by_d[d]), tab))
print('rows', len(rows), 'degrees', sorted(by_d))
print('PASS' if not fails else 'FAIL', fails)
sys.exit(1 if fails else 0)
