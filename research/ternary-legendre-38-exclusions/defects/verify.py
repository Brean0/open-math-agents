"""Decode the deterministic completed-chunk boundary and check compressed arithmetic."""
from math import comb
from pathlib import Path
from random import Random
import re
here=Path(__file__).resolve().parent
record=(here/'defects38.log').read_text()
checkpoint=int((here/'defects38.checkpoint').read_text())
assert record.splitlines()[0].endswith('resume=0')
end=record.splitlines()[-1]
if 'WALL-TIME CAP at chunk' in end:
    assert int(re.search(r'chunk (\d+)',end)[1])==checkpoint
elif not end.startswith('EXHAUSTED all scheduled families'):
    raise SystemExit('Wait for a terminal run.')
families=[(0,1),(1,1),(0,2),(1,2),(2,2),(0,3),(1,3),(2,3),(2,4)]
cursor=0; closed=[]
for l,r in families:
    eqmax=6 if l==r else 12
    chunks=6*comb(6,r); length=(eqmax+1)*chunks
    if checkpoint>=cursor+length:closed.append((l,r))
    elif cursor<checkpoint:
        done,extra=divmod(checkpoint-cursor,chunks)
        print('Partial family:',(l,r),'fully completed equal-column splits:',list(range(done)),
              'additional completed chunks:',extra,'of',chunks,'at split',done)
    cursor+=length
print('Fully completed families:',closed, 'and total complete chunks:', checkpoint, 'of',cursor)
assert 0<=checkpoint<=cursor and 'VERIFIED WITNESS' not in record
for m in re.finditer(r'FAMILY .*? next_chunk=(\d+) hits_so_far=(\d+)',record):
    assert int(m[1])<=checkpoint
print('Compressed candidates at the start of the final logged split:',int(m[2]))
rng=Random(3819)
mask=(1<<19)-1
def rot(x,k):return ((x>>k)|(x<<(19-k))) & mask
for _ in range(1000):
    v=[rng.randrange(6) for i in range(19)]
    equal=sum(1<<i for i,t in enumerate(v) if t<3)
    phase=[sum(1<<i for i,t in enumerate(v) if t%3==c) for c in range(3)]
    for d in range(1,10):
        direct=[0,0,0]
        for i,a in enumerate(v):
            b=v[(i+d)%19];direct[(b-a)%3]+=(2 if a<3 else -1)*(2 if b<3 else -1)
        h=rot(equal,d);one=equal^h;both=equal&h
        for t in range(3):
            matches=0
            for c in range(3):matches|=phase[c]&rot(phase[(c+t)%3],d)
            val=matches.bit_count()-3*(matches&one).bit_count()+3*(matches&both).bit_count()
            assert direct[t]==val
print('Independent arithmetic check: all three coefficients matched at nine shifts in 1000 test words.')
