"""Rational arithmetic checks for the deterministic coefficient certificate."""
from fractions import Fraction as Q
from math import factorial

r = Q(5, 2)
tolerance = Q(1, 4096)
width = Q(1, 2**20)
degree = 24

def poly(z):
    return (z+1)*(z+3)*(z+6)/64

def first(z):
    return (3*z*z+20*z+27)/64

# Bound the prefix exponential sum by 13 and the high-order tails by geometric series.
series = sum(r**j/factorial(j) for j in range(25))
assert series + (r**25/factorial(25))/(1-r/26) < 13
for order in range(4):
    j = degree + 1 - order
    term = (1+j+order)*r**j/factorial(j)
    ratio = r*Q(2+j+order,(j+1)*(1+j+order))
    assert 13*width + term/(1-ratio) < tolerance

# Negative real roots imply the minimum of the modulus on a circle is at -radius.
assert poly(-Q(5,4)) < -tolerance
assert first(-Q(3,2)) > tolerance
assert max(poly(-Q(9,4)), first(-Q(9,4))) == -Q(45,1024)
assert min(-poly(-r), -first(-r), Q(5,64), Q(6,64)) > tolerance
print("All four uniform approximation bounds and the circle and convexity margins passed.")
