"""Replay the greedy rule. Accept one argument for the length (default 3500)."""
import itertools
import math
import sys
from functools import lru_cache

@lru_cache(maxsize=None)
def factors(v):
    result = set()
    d = 2
    while d * d <= v:
        if v % d == 0:
            result.add(d)
            while v % d == 0:
                v //= d
        d += 1
    if v > 1:
        result.add(v)
    return frozenset(result)

def check(length):
    a = [1, 2, 3]
    used = set(a)
    seen = {2, 3}
    debuts = {}
    trigger = [None] * 3
    first_unused = 4
    for i in range(3, length):
        first, middle, last = a[-3:]
        difference = factors(first) ^ factors(last)
        p = max(difference, default=0)
        def eligible(v):
            return v % p == 0 if p else math.gcd(v, middle) > 1
        v = next(v for v in itertools.count(first_unused) if v not in used and eligible(v))
        trigger.append(p)
        a.append(v)
        used.add(v)
        while first_unused in used:
            first_unused += 1
        fresh = factors(v) - seen
        if fresh:
            assert len(fresh) == 1
            q, = fresh
            assert q > max(seen) and factors(v // q) == {v // q}
            debuts[i] = (v // q, q)
        seen |= factors(v)
    cases = [0, 0, 0]
    longest = 0
    for i, (r, q) in debuts.items():
        if i + 5 >= length:
            continue
        j = i
        while j + 5 < length:
            partner, q = debuts[j]
            assert partner == r
            s = 3 if r == 2 else 2
            assert a[j:j+3] == [r*q, q, s*q]
            assert trigger[j+3] == max(r, s)
            if r <= 3:
                cases[0] += 1
                break
            x = a[j+3]
            assert x < 2*r*q and x % q != 0
            if j + 3 not in debuts:
                assert max(factors(x)) < q
                assert a[j+4] == 3*q and trigger[j+5] == 3
                cases[1] += 1
                break
            nr, nq = debuts[j+3]
            assert r == nr and q < nq and x == r*nq
            cases[2] += 1
            j += 3
            longest = max(longest, (j-i)//3)
    print(f'{length} terms; {len(debuts)} debuts; small-partner endpoints={cases[0]}; '
          f'large-partner endpoints={cases[1]}; restarts including overlaps={cases[2]}; '
          f'longest chain of restarts={longest}; largest term={max(a)}')
    print('First 21 terms:', *a[:21])

if __name__ == '__main__':
    check(int(sys.argv[1]) if len(sys.argv) > 1 else 3500)
