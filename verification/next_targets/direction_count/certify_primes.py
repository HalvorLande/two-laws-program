"""Prime n: any order-sensitive call has a transitive derived group, so it needs >= ceil(log2 n) extra bits (order_replay.md),
and at degree 2k+2 its worst delay is at least the tree floor. Where that optimistic rival still loses, the commuting step is certified."""
from analyze import *
def tree(n,deg):
    seen,layer,r=1,deg,0
    while seen<n: seen+=layer; layer*=deg-1; r+=1
    return r
S=[r for r in load("small")+load("large")+load("dense") if prime(r["n"]) and r["n"]>100]
for rec in REC:
    for m in (1,2):
        for k in (2,3):
            good=[];bad=[];early=[]
            for r in S:
                n=r["n"]; c=REC[rec](n); b=ceil(log2(n))
                for p in r["paths"]:
                    D=p[0]
                    if stop(D,c/m)<k: continue
                    com=m*(D[k-1]-D[k])/c; riv=m*(D[k-1]-tree(n,2*k+2))/(c+b)
                    if com>=1: (good if com>riv else bad).append(n)
                    elif riv>=1: early.append(n)
            g,b_,e=set(good)-set(bad),set(bad),set(early)
            print(f"{rec} m={m} step {k}->{k+1}: commuting step certified best at {len(g)} primes, not certified at {len(b_)}"
                  +(f" (from {min(b_)} to {max(b_)})" if b_ else "")+f"; stop at {k} not certified at {len(e)}"+(f" (from {min(e)})" if e else ""))
