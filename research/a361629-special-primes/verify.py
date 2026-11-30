"""Audit prime-block invariants against A361629, using least unused multiples."""
from collections import defaultdict
from math import isqrt


def factors_up_to(n):
    spf = list(range(n+1))
    for d in range(2, isqrt(n)+1):
        if spf[d] == d:
            for k in range(d*d, n+1, d):
                if spf[k] == k:
                    spf[k] = d
    return spf


def factors(n, spf):
    ds = set()
    while n > 1:
        if n >= len(spf):
            d = next((j for j in range(2, isqrt(n)+1) if n % j == 0), n)
            ds.add(d)
            while n % d == 0:
                n //= d
            continue
        p = spf[n]
        ds.add(p)
        while n % p == 0:
            n //= p
    return ds


def power_of_two(x):
    return x > 0 and (x & (x-1)) == 0


def audit(count):
    spf = factors_up_to(20 * count)
    a, used = [1, 2], {1, 2}
    first_multiplier = defaultdict(lambda: 1)
    r, c, start = 2, 1, 1
    ordinary = set()
    spontaneous, propagated, pure = [], [], []
    introductions = 0
    for n in range(2, count):
        x,y = a[-2:]
        sx,sy = factors(x,spf),factors(y,spf)
        t = max((sx ^ sy) or (sx | sy))
        u = first_multiplier[t]
        while t*u in used:
            u += 1
        first_multiplier[t] = u+1
        z = t*u
        if n < 1200:
            assert z == next(j for j in range(t, z+1,t) if j not in used)
        if r>3 and n >= start+2:
            assert r in sx or r in sy
            if (r in sx) != (r in sy):
                assert t == r
            if t != r:
                assert t*r in used and z%r != 0
            if t == 2:
                if n == start+2:
                    assert c == 2
                    propagated.append((n+1,r,z))
                else:
                    lo,hi=sorted((x//r,y//r))
                    assert hi-lo == 1 and (lo==r or hi==r)
                    assert power_of_two(lo) or power_of_two(hi)
                    spontaneous.append((n+1,r,z))
                if power_of_two(z):
                    pure.append((n+1,r,z))
        primes = factors(z,spf)
        new = [s for s in primes if s>r]
        if new:
            s, = new
            assert all(spf[k]!=k for k in range(r+1,s))
            assert s < 2*r and z==t*s
            r,c,start=s,t,n
            ordinary.clear()
            introductions += 1
        elif z%r == 0 and n>start:
            assert t==r
            least=1 if not ordinary else max(ordinary)+1
            if least==c:
                least += 1
            assert z//r==least
            ordinary.add(least)
        assert z not in used
        used.add(z); a.append(z)
    assert a[:14] == [1,2,4,6,3,8,9,12,10,5,14,7,16,21]
    print(f'{count} terms, {introductions} new prime blocks, last leading prime {r}')
    print('spontaneous trigger 2 (index, leading prime, output):', spontaneous)
    print('propagated trigger 2 (index, leading prime, output):', propagated)
    print('pure powers of 2 produced in these blocks:', pure)


if __name__ == '__main__':
    audit(30000)
