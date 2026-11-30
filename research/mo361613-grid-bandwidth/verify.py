"""Exact rational-projection layouts for finite subsets of the square lattice."""
from fractions import Fraction
from itertools import combinations, product


def projection_layout(points):
    """Return (maximum unit-strip population, ordered vertices, slope numerator)."""
    points = tuple(sorted(points))
    n = len(points)
    if not n or len(set(points)) != n:
        raise ValueError("expected a nonempty set of distinct lattice points")
    best = None
    for i in range(n):
        slope = 2 * i - n
        heights = sorted((n * y - slope * x, (x, y)) for x, y in points)
        left = 0
        largest = 0
        for right, (height, _) in enumerate(heights):
            while height - heights[left][0] > n:
                left += 1
            largest = max(largest, right - left + 1)
        if best is None or largest < best[0]:
            best = largest, [point for _, point in heights], slope
    return best


def verify(points):
    n = len(points)
    population, ordering, _ = projection_layout(points)
    rank = {point: j for j, point in enumerate(ordering)}
    bandwidth = max((abs(rank[x, y] - rank[v]) for x, y in points
                     for v in ((x + 1, y), (x, y + 1)) if v in rank), default=0)
    harmonic = sum((Fraction(1, j) for j in range(1, n)), Fraction())
    assert bandwidth < population
    assert population * (population - 1) <= 4 * n * harmonic - 2 * (n - 1)
    return bandwidth


def main():
    small = tuple(product(range(4), range(3)))
    count = sum(1 for n in range(1, 13) for pts in combinations(small, n) if verify(pts) >= 0)
    assert count == 4095
    print(f"Checked all {count} nonempty subsets of a 4 by 3 grid.")
    square = tuple(product(range(12), repeat=2))
    for label, pts in (("12 by 12 square", square),
                       ("perforated square", tuple((x,y) for x,y in square if (x+2*y) % 5)),
                       ("two long arms", tuple((x,0) for x in range(56))+
                                         tuple((0,y) for y in range(1,65))),
                       ("widely spaced components", ((0,0),(1,0),(0,1),
                           (10**30,10**30),(10**30+1,10**30)))):
        print(f"{label}: {len(pts)} vertices, layout bandwidth {verify(pts)}")


if __name__ == "__main__":
    main()
