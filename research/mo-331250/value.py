"""Compute exact finite-horizon thresholds for MathOverflow 331250."""
from fractions import Fraction as Q

INF = None


def combine(head, tail):
    """Supremum of starting ratios compatible with both child requirements."""
    if tail is INF:
        return INF if head is INF else 1 + head
    if head is INF:
        return tail
    return min(tail, tail * (1 + head) / (1 + tail))


def rows(depth):
    result = [[INF, Q(0)]]
    for _ in range(depth):
        previous = result[-1]
        half = len(previous) - 1
        current = [INF] * (half + 1)
        for wins in range(half + 1, 2 * half + 1):
            options = [combine(previous[i], previous[wins-i])
                       for i in range(wins-half, half+1)]
            current.append(INF if INF in options else max(options))
        result.append(current)
    return result


def wins(row, ratio):
    if ratio <= 0:
        return len(row) - 1
    return sum(t is INF or ratio < t for t in row[1:])


def direct_step(previous, ratio):
    """Maximize directly over stake intervals in the two child step functions."""
    capacity = len(previous) - 1
    cuts = {Q(0), Q(1), ratio, max(Q(1), ratio) + 1}
    for t in previous:
        if t is not INF:
            cuts.add(ratio - t)
            if t > 0:
                cuts.add(1 - ratio / t)
    cuts = sorted(x for x in cuts if x >= 0)
    stakes = cuts[1:] + [(a+b)/2 for a,b in zip(cuts,cuts[1:])]
    return max((capacity if x >= ratio else wins(previous, ratio-x))
               + (0 if x >= 1 else wins(previous, ratio/(1-x))) for x in stakes)


if __name__ == "__main__":
    table = rows(8)
    assert table[1] == [INF, INF, Q(0)]
    assert table[2] == [INF, INF, INF, Q(1), Q(0)]
    checks = 0
    for previous, current in zip(table[:6],table[1:7]):
        finite = sorted(set(t for t in current if t is not INF))
        samples = {Q(i,8) for i in range(1,65)} | set(finite)
        samples.update((a+b)/2 for a,b in zip(finite,finite[1:]))
        for a in samples:
            if a > 0:
                assert direct_step(previous,a) == wins(current,a), (a, current)
                checks += 1
    print(f"Direct stake maximization agrees at all {checks} test points.")
    for a in [Q(1),Q(6,5),Q(3,2),Q(2),Q(5,2),Q(3)]:
        print(a, [str(Q(wins(row,a),len(row)-1)) for row in table[1:]])
