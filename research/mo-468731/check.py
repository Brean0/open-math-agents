"""Independent finite-n checks for the rate action and its limiting integral."""
from math import exp, fsum, isclose, log, log1p, sqrt

constant = 0.5 + log(2) - 0.75*log(3)
assert isclose(constant, 0.3691879640588631, abs_tol=1e-14)
for n in (1, 8, 100, 10000, 1000000):
    root=sqrt(n)
    deltas=[root/(sqrt(i)+sqrt(i-1)) for i in range(1,n+1)]
    assert isclose(fsum(deltas), n, rel_tol=1e-14)
    assert all(u>=v for u,v in zip(deltas,deltas[1:]))
    rate=fsum(u-log1p(u) for u in deltas)/n
    assert 0 < rate < constant+1e-14
    print(f"n={n} finite upper-bound exponent={rate:.12f} limiting exponent={constant:.12f}")
