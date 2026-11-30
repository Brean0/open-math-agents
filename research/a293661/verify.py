"""Audit the frozen length-2-to-19 logs using only Python's standard library."""
from itertools import chain
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent
# The OEIS %S,%T,%U lines give these first 42 values in decimal. The comments
# give the count of every length and the 48-term cutoff used for calibration.
OEIS_PREFIX = [
    13,29,31,41,43,47,59,61,607,719,751,761,971,1021,1657,1759,1787,1913,
    1993,2011,2687,3019,3659,3673,3677,3803,3919,4073,49103,56299,62207,
    105341,130681,177007,188249,195277,235513,237151,251501,259019,4127707,6807419,
]


def primitive_roots(length, word_count):
    """Subtract proper periods from a count of labelled closed words."""
    roots = {}
    for k in range(1, length + 1):
        if length % k == 0:
            roots[k] = word_count(k) - sum(v for d, v in roots.items() if k % d == 0)
    assert roots[length] % length == 0
    return roots[length] // length


def surviving_closed_words(k, n, p):
    if not p:
        return 4**k
    scale = pow(8, n, p) - 1
    trace = 0
    for initial in range(1, p):
        ways = [int(i == initial) for i in range(p)]
        for _ in range(k):
            ways = [0] + [
                sum(ways[r] for r in range(1, p) for dig in (1, 3, 5, 7)
                    if (8*r - scale*dig - s) % p == 0)
                for s in range(1, p)
            ]
        trace += ways[initial]
    return trace


def is_prime(v):
    return v >= 2 and all(v % d for d in range(2, isqrt(v)+1))


all_terms = []
proofs = 0
for n in range(2, 20):
    stats = tuple(map(int, (ROOT / f"complete-{n}.txt").read_text().split()))
    length, total, discarded, reachable, small, mr, trial, cycles = stats
    assert length == n
    assert total == primitive_roots(n, lambda k: 4**k)
    p = 3 if n % 2 else 5 if n % 4 == 2 else 0
    assert reachable == primitive_roots(n, lambda k: surviving_closed_words(k, n, p))
    assert discarded + reachable == total and small + mr + trial + cycles == reachable
    files = tuple(ROOT.glob(f"cycle-{n}-*.txt"))
    assert len(files) == cycles
    for f in files:
        terms = list(map(int, f.read_text().split()))
        octal = format(terms[0], "o")
        rotations = [int(octal[i:] + octal[:i], 8) for i in range(n)]
        assert len(octal) == n and len(set(rotations)) == n
        assert rotations == terms and min(terms) == terms[0] and all(map(is_prime, terms))
        all_terms.extend(terms)
    assert n*cycles == {2: 8, 4: 20, 6: 12, 8: 8}.get(n, 0)
    proofs += total
assert len(all_terms) == len(set(all_terms)) == 48
assert sorted(all_terms)[:len(OEIS_PREFIX)] == OEIS_PREFIX
print("48 certified terms; published 42-value prefix and all four length counts agree.")
print(f"Primitive necklaces through length 19: {proofs:,}.")
print("Full list:", ", ".join(map(str, sorted(all_terms))))
