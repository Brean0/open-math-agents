"""Check the carry construction and enumerate the five residual small moduli."""
from math import comb, prod

def prime_powers(n):
    factors = []
    d = 2
    while d * d <= n:
        a = 0
        while n % d == 0:
            a += 1
            n //= d
        if a:
            factors.append((d,a))
        d += 1
    if n > 1:
        factors.append((n,1))
    return factors

def crt(congruences):
    modulus = prod(m for _,m in congruences)
    return sum(r * (modulus // m) * pow(modulus // m, -1, m)
               for r,m in congruences) % modulus

def binomial_valuation(k, p):
    value = 0
    d = p
    while d <= 2*k:
        value += (2*k)//d - 2*(k//d)
        d *= p
    return value

def small_table(n):
    covered = {}
    for k in range(1,n*n//2+4):
        r=(comb(2*k,k)+k)%n
        covered.setdefault(r,k)
        if len(covered)==n:
            return k
    raise AssertionError(n)

def check_general(n, factors):
    _,e=factors[0]
    h=2**e
    bad=h*(2**(e-1)-1)
    choices=[(q,a) for q,a in factors[1:] if q>=5 or a>=2]
    q0,a0=choices[0]
    exact=0
    alternate=0
    for r in range(n):
        congruences=[(bad+r%h,2**(2*e-1))]
        second=list(congruences)
        for q,a in factors[1:]:
            base=q**a
            v=r%base + base*(base-1)
            congruences.append((v,base**2))
            second.append((v-(q**(2*a-1) if q==q0 else 0),base**2))
        assert prod(m for _,m in congruences)==n*n//2
        k0,k1=crt(congruences),crt(second)
        assert k0!=k1
        k=k0 if k0!=bad else k1
        alternate+=int(k==k1)
        assert 0<k and 2*k<n*n and k%n==r
        assert all(binomial_valuation(k,p)>=a for p,a in factors)
        if k<=1200:
            assert (comb(2*k,k)+k)%n==r
            exact+=1
    return exact,alternate

if __name__ == '__main__':
    for n in (6,12,24,48,96):
        print(f'n={n}, least coverage index={small_table(n)}')
    totals=[0,0,0,0]
    for n in range(2,513,2):
        f=prime_powers(n)
        if not any(q>=5 or a>=2 for q,a in f[1:]):
            continue
        exact,alternate=check_general(n,f)
        totals=[totals[0]+1,totals[1]+n,totals[2]+exact,totals[3]+alternate]
    print('moduli, residues, exact binomial checks, alternative CRT witnesses:',*totals)
