"""Two independent exact permanent calculations and primality certificates by trial division."""
from itertools import permutations
from math import gcd, prod, isqrt
def permanent(weights,mod=0):
    a=[1]+[0]*255
    for mask in range(1,256):
        i=mask.bit_count()-1
        a[mask]=sum(a[mask^(1<<j)]*(pow(weights[j],i,mod) if mod else weights[j]**i)
                    for j in range(8) if mask>>j&1)
        if mod:a[mask]%=mod
    return a[-1]
def brute(w,p=0):
    n=sum(prod(x**i for i,x in enumerate(perm)) for perm in permutations(w))
    return n%p if p else n
rows=list(range(1,9))
ordinary=permanent(rows)
assert ordinary==brute(rows)==280486193644638162542592
f={2:13,3:4,7:1,11:1,17:1,61:1,3257:1,4271:1,380557:1}
assert prod(p**e for p,e in f.items())==ordinary
assert all(all(p%i for i in range(2,isqrt(p)+1)) for p in f)
print('ordinary permanent:',ordinary,'factorization:',f)
for p in (3257,4271,380557):
    for d in range(2,p):
        if gcd(d,p-1)!=1:continue
        w=[pow(i,d,p) for i in rows]
        val=permanent(w,p)
        if val:
            assert brute(w,p)==val
            print(p,'twist',d,'permanent residue',val);break
    else:raise AssertionError(p)
