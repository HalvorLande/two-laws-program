"""Finite routing control. Symbols S,S^-1,F,F^-1 all retained."""
import json
from collections import Counter
from math import gcd

n=1228
m=n//2
mask=(1<<m)-1

def shift(x,b):
    return ((x<<b)&mask) | (x>>(m-b))

def diameter_odd(a,b):
    # Vertices 2i connect to 2(i+r)+1, r in {0,-1,a,b} mod m.
    # Reflection about edge 0,1 exchanges the two rows.
    x,y=1,0
    d=0
    while x != mask or y != mask:
        x,y=(x | y | shift(y,1) | shift(y,m-a) | shift(y,m-b),
             y | x | shift(x,m-1) | shift(x,a) | shift(x,b))
        d+=1
    return d

def literal(u,v,all_sources=False):
    f=[(i+(v if i%2 else u))%n for i in range(n)]
    assert len(set(f))==n
    assert all(f[(i+2)%n]==(f[i]+2)%n and f[f[(i+1)%n]]==(f[f[i]]+1)%n for i in range(n))
    inv=[0]*n
    for i,j in enumerate(f):
        inv[j]=i
    def diameter(start):
        dist=[-1]*n
        dist[start]=0
        q=[start]
        for i in q:
            for j in [(i+1)%n,(i-1)%n,f[i],inv[i]]:
                if dist[j]<0:
                    dist[j]=dist[i]+1
                    q.append(j)
        assert len(q)==n
        return max(dist)
    if all_sources: return max(map(diameter,range(n)))
    return max(diameter(0),diameter(1))

def run():
    counts=Counter()
    winners=[]
    best=n
    for u in range(1,n,2):
        for v in range(1,u,2):
            d=diameter_odd((u-1)//2,(-(v+1)//2)%m)
            counts[d]+=2
            if d<best:
                winners=[]
                best=d
            if d==best:
                winners.append((u,v))
    assert sum(counts.values())==m*(m-1)
    different=[]
    for u in range(0,m,2):
        d=literal(u,u+m)
        different.append((d,u))
    assert best<min(different)[0]
    for u,v in winners:
        assert literal(u,v)==best and literal(v,u)==best
    commuting=min(literal(d,d) for d in range(1,m+1))
    assert commuting==25 and best==13 and min(different)[0]==18
    assert len(winners)==4514 and winners[0]==(87,61)
    checks={(108,108):25,(324,938):18,(87,61):13}
    for offsets,d in checks.items():
        assert literal(*offsets,all_sources=True)==d
    return dict(sites=n,commuting_best=commuting,all_sources={str(k):v for k,v in checks.items()},odd_histogram=dict(sorted(counts.items())),even_best=min(different)[0],
                best=best,odd_unordered_winners=len(winners),sample=winners[:8],
                derived_orders=sorted({n//gcd(n,u-v) for u,v in winners}))

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
