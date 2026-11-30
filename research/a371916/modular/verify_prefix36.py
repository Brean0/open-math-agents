"""Check the prefix certificate using the four-dimensional companion matrix."""
from pathlib import Path
from fractions import Fraction as Q

def mul(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]

T=[[0,1,0,0],[0,0,1,0],[0,0,0,1],[1,1,1,1]]
powers=[[[int(i==j) for j in range(4)] for i in range(4)]]
for _ in range(39):powers.append(mul(powers[-1],T))
start=powers[13][0]
assert sum(start)>=1000 and min(start)>0
reach=Q(1);rows=0
for l in Path(__file__).with_name('prefix36.tsv').read_text().splitlines():
    n,a,b,e=map(int,l.split())
    assert 13<=n<=39 and 1000<=a<b<=10000 and e>=-3
    assert all('0' in str(s) for s in range(a,b))
    target=powers[n][0]
    allowed_lo=max(Q(a*x,y)*Q(10)**e for x,y in zip(start,target))
    allowed_hi=min(Q(b*x,y)*Q(10)**e for x,y in zip(start,target))
    assert allowed_lo<=reach<allowed_hi
    reach=allowed_hi;rows+=1
assert reach>=10
print(f'{rows} verified half-open significand intervals cover [1,10).')
print('For four arbitrary positive integer starters, a term with a zero in its first four digits occurs at index 13..39 of the ordinary linear recurrence.')
print('For the nonlinear recurrence a genuine digit deletion therefore occurs in every 36 consecutive transitions.')
