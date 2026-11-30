"""Audit of the recorded quadrillion extension, without rerunning it."""
from math import isqrt
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
log=(root/'through-quadrillion.log').read_text().splitlines()
invocation=re.search(r"command = '[^']*/fast (\d+) (\d+) 0 0 30'",(root/'heartbeat.py').read_text())
left,right=map(int,invocation.groups())
reports=[tuple(map(int,m.groups())) for l in log if
         (m:=re.match(r'window (\d+) of (\d+) cumulative lifts (\d+) short (\d+) candidates (\d+) ',l))]
assert [r[0] for r in reports]==[0,*range(127,6412,128),6411]
assert all(r[1]==6412 for r in reports)
assert all(all(u<=v for u,v in zip(a[2:],b[2:])) for a,b in zip(reports,reports[1:]))
print('ENDPOINTS inclusive',left,right-1,'FINAL RECORD',reports[-1])

# Independently enumerate all cyclic 19-primorial components from its first
# gap of 22 (between residues 1 and 23); the final component wraps to W+1.
W=9699690
wheel=bytearray([1])*W
for p in (2,3,5,7,11,13,17,19):
    wheel[::p]=bytes(len(wheel[::p]))
components=[]
previous=0
size=0
for z in range(23,W+2):
    if wheel[z%W]:
        if z-previous>10:
            if size>=30: components.append((start,previous,size))
            start=z
            size=0
        size+=1
        previous=z
if size>=30:components.append((start,previous,size))
assert len(components)==6412
assert max(s for _,_,s in components)<128
# Recompute the number of placements from window endpoints alone.
placements=sum(right//W+1-(left-b)//W for _,b,_ in components)
assert placements==reports[-1][2]
print('INDEPENDENT WHEEL',len(components),'components,',placements,'placements, max size',max(s for _,_,s in components))

def trial_sieve(n):
    s=bytearray([1])*(n+1)
    s[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if s[p]:
            start=p*p
            s[start::p]=bytes((n-start)//p+1)
    return [i for i,b in enumerate(s) if b]

def mr(n):
    if n<2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0:return n==p
    assert n<1<<64
    d=n-1
    while d%2==0:d//=2
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        if a%n==0:continue
        u=pow(a,d,n)
        if u in (1,n-1):continue
        t=d
        while t<n-1 and u!=n-1:
            u=u*u%n
            t*=2
        if u!=n-1:return False
    return True

def chains(values):
    run=[]
    for v in values:
        if run and v>run[-1]+10:
            yield run
            run=[]
        run.append(v)
    if run:yield run

intervals=[(left-300,left+300),(10**14-300,10**14+300),(10**15-300,10**15+300),
           (right-300,right+300)]
record=max(tuple(map(int,m.groups())) for l in log if
           (m:=re.match(r'chain (\d+) from (\d+) to (\d+)',l)))
intervals.append((record[1]-25,record[2]+25))
primes=trial_sieve(isqrt(max(b for a,b in intervals)))
for a,b in intervals:
    flags=bytearray([1])*(b-a+1)
    for p in primes:
        if p*p>b:break
        first=max(p*p,(a+p-1)//p*p)
        if first<=b:flags[first-a::p]=bytes((b-first)//p+1)
    actual=[a+i for i,v in enumerate(flags) if v]
    assert actual==[n for n in range(a,b+1) if mr(n)]
    longest=max(chains(actual),key=len)
    print('DIRECT',a,b,'primes',len(actual),'longest',len(longest),longest[0],longest[-1])
    if a==record[1]-25:
        run=[p for p in actual if record[1]<=p<=record[2]]
        assert len(run)==record[0] and max(v-u for u,v in zip(run,run[1:]))<=10
        print('record in candidates',record)
assert record[0]==13
