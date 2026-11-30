"""Compare a direct marked-cell count and the row-degree formula."""
from itertools import permutations


def counts(n, bands):
    result = {}
    for a in range(1, n):
        for b in range(a, n):
            cells = lambda t: [(i, j) for i in range(n) for j in range(n)
                               if i != j and bands[abs(i-j)-1] >= t]
            small, large = cells(b), cells(a)
            u = [sum(i == row for i, j in small) for row in range(n)]
            v = [sum(i == row for i, j in large) for row in range(n)]
            actual = sum(i != k and j != l for i, j in small for k, l in large)
            formula = len(small)*len(large) - 2*sum(i*j for i, j in zip(u, v)) + len(small)
            assert actual == formula
            assert a != b or actual % 2 == 0
            result[a, b] = actual
    return result


for size in range(2, 7):
    identity = tuple(range(1, size))
    canonical = counts(size, identity)
    checks = 0
    for perm in permutations(identity):
        values = counts(size, perm)
        assert all(value >= canonical[key] for key, value in values.items())
        checks += len(values)
    print(f"Order {size}: checked {checks} band-order/threshold pairs.")
