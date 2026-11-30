"""Optimal lower density of trailing zeros in the last-digit model, with exact dual and cycle certificates."""
from fractions import Fraction
from itertools import product

def event_graph():
    digits=range(1,10)
    events=[v for v in product(digits,repeat=4) if sum(v)%10==0]
    indices={v:i for i,v in enumerate(events)}
    edges=[]
    for u,ev in enumerate(events):
        for replacement in digits:
            state=ev[1:]+(replacement,)
            n=1
            while rem:=sum(state)%10:
                state=state[1:]+(rem,);n+=1
                assert n<=71
            edges.append((u,indices[state],n,replacement))
    return events,edges

def main():
    vertices,edges=event_graph();N=len(vertices)
    # Starting at any vertex handles every component.
    paths=[[0]*N]
    for _ in range(N):
        old=paths[-1];cur=[-10**10]*N
        for u,v,w,_ in edges:
            if old[u]+w>cur[v]:cur[v]=old[u]+w
        paths.append(cur)
    val=max(min(Fraction(paths[N][v]-paths[k][v],N-k) for k in range(N)) for v in range(N))
    p,q=val.numerator,val.denominator
    # A potential with D(v)>=D(u)+q*w-p checks the upper bound on every cycle.
    dist=[0]*N
    for i in range(N):
        changed=False
        for u,v,w,_ in edges:
            x=dist[u]+q*w-p
            if x>dist[v]:
                changed=True;dist[v]=x
        if not changed:break
    assert all(q*w<=p+dist[v]-dist[u] for u,v,w,_ in edges)
    # A cycle along equality edges checks that the upper bound is attained.
    tight={u:[] for u in range(N)}
    for u,v,w,z in edges:
        if dist[v]==dist[u]+q*w-p:tight[u].append((v,w,z))
    path=[];done=set();at={}
    def dfs(u):
        if u in at:return path[at[u]:]
        if u in done:return []
        at[u]=len(path)
        for v,w,z in tight[u]:
            path.append((u,v,w,z));cycle=dfs(v)
            if cycle:return cycle
            path.pop()
        del at[u];done.add(u)
        return []
    cycle=next(c for u in range(N) if (c:=dfs(u)))
    assert sum(w for _,_,w,_ in cycle)*q==p*len(cycle)
    named={}
    for value,states in [(12,["1379","3917","7193","9731"]),(6,["5113","5339","5771","5997"]),(16,["5131","5393","5717","5979"])]:
        for state in states:named[tuple(map(int,state))]=value
    assert all(dist[i]==named.get(v,0) for i,v in enumerate(vertices))
    potential={}
    for state in product(range(1,10),repeat=4):
        v=state;h=0
        while rem:=sum(v)%10:
            v=v[1:]+(rem,);h+=1;assert h<=70
        potential[state]=named.get(v,0)-h
    assert (min(potential.values()),max(potential.values()))==(-54,16)
    for v,F in potential.items():
        e=sum(v)%10
        for z in ([e] if e else range(1,10)):
            assert 1<=55*int(e==0)+potential[v[1:]+(z,)]-F
    print('all 6561 state potentials range from -54 to 16; every one-step inequality verified')
    print('event vertices',N,'edges',len(edges))
    print('maximum average inter-event interval',val,'minimum trailing-zero frequency',1/val)
    print('potential range',min(dist),max(dist))
    print('attaining cycle (pre-event four digits, new units digit, gap)')
    for u,v,w,z in cycle:print(''.join(map(str,vertices[u])),z,w)
if __name__=='__main__':main()
