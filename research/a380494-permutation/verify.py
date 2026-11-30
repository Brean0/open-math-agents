"""Finite independent checks for the decimal complement identity and greedy convention."""
from itertools import count

def digit_sum(n):
    return sum(map(int, str(n)))

def direct_prefix(n):
    terms = [1]
    used = {1}
    for _ in range(n - 1):
        d = digit_sum(terms[-1]) + 1
        next_term = next(v for v in count(1) if v not in used and v % d == 0)
        terms.append(next_term)
        used.add(next_term)
    return terms

def multiples_prefix(n):
    terms = [1]
    used = {1}
    first_multiple = {}
    for _ in range(n - 1):
        d = digit_sum(terms[-1]) + 1
        v = first_multiple.get(d, d)
        while v in used:
            v += d
        first_multiple[d] = v + d
        terms.append(v)
        used.add(v)
    return terms

for k in range(1, 6):
    for d in range(1, 10**k+1):
        assert digit_sum(d*(10**k-1)) == 9*k
p = direct_prefix(1000)
assert p == multiples_prefix(1000)
assert len(set(p)) == 1000
for t in range(2, 5):
    k = (10**t-1)//9
    assert 18*k+1 < 10**k
    assert digit_sum((18*k+1)*(10**k-1)) == 10**t-1
print('111110 complement identities; 1000 exact greedy terms by two methods.')
print('First 20 terms:', *p[:20])
