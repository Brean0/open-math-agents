"""Compare both forms of the A361133 update and audit all observed introductions."""

from functools import lru_cache
from itertools import count
from math import gcd


@lru_cache(maxsize=None)
def prime_divisors(n):
    result = set()
    d = 2
    while d * d <= n:
        if n % d == 0:
            result.add(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        result.add(n)
    return frozenset(result)


def check(length):
    a = [1, 2, 3]
    used = set(a)
    seen_primes = {2, 3}
    introductions = []
    fallback_count = 0
    for _ in range(3, length):
        h, i, j = a[-3:]
        difference = prime_divisors(h) ^ prime_divisors(j)
        if difference:
            p = max(difference)
            v = next(t for t in count(1) if t not in used and t % p == 0)
        else:
            fallback_count += 1
            v = next(t for t in count(1) if t not in used and gcd(t, i) > 1)
            p = min(prime_divisors(gcd(i, v)))
        assert p in seen_primes
        assert v == next(p*k for k in count(1) if p*k not in used)
        new = prime_divisors(v) - seen_primes
        if new:
            r, = new
            assert v == p*r and r > max(seen_primes)
            assert all(prime_divisors(s) != {s} or s in seen_primes for s in range(2, r))
            introductions.append((len(a), r))
            seen_primes.add(r)
        a.append(v)
        used.add(v)
    for n, r in introductions:
        if n + 1 < length:
            assert a[n+1] == r
    assert a[:29] == [1,2,3,6,9,4,12,8,10,5,15,18,20,21,7,14,24,28,16,27,35,42,49,25,56,22,11,33,30]
    assert len(used) == length and fallback_count > 0
    prime_terms = [v for v in a if prime_divisors(v) == {v}]
    assert prime_terms == sorted(prime_terms)
    print(f'{length} terms, {len(introductions)} new primes after the seeds, {fallback_count} fallback steps; all checks passed')


if __name__ == '__main__':
    check(1500)
