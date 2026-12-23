"""Windows for exactly three under other readings, from the size formula (extrapolation, not a computation of diameters)."""
import json, math
from analyze import G
from math import lgamma, log, exp
def ln(x,k,g=True): return ((G.get(k,1.21) if g else 1) , (lgamma(k+1)+x*log(10)-k*log(2))/k)
def D(x,k,g=True): a,b=ln(x,k,g); return a*exp(b)-.5
def solve(f,lo=.5,hi=400):
    """first log10 n after which f>=0"""
    x=lo; last=None
    if f(hi)<0: return None
    for _ in range(80):
        m=(lo+hi)/2
        if f(m)>=0: hi=m
        else: lo=m
    return hi
def L(x): return x*log(10)/log(2)
R={}
for name,tau in {"theta*c/m = 2log2 n /8":lambda x:L(x)/4,"2log2 n":lambda x:2*L(x),"8log2 n":lambda x:8*L(x),"32log2 n":lambda x:32*L(x),"128log2 n":lambda x:128*L(x),
  "constant 20":lambda x:20,"constant 1000":lambda x:1e3,"(log2 n)^2":lambda x:L(x)**2,"(log2 n)^3":lambda x:L(x)**3}.items():
    w=[solve(lambda x:D(x,k)-D(x,k+1)-tau(x),lo=1) for k in (2,3)]; R[name]=w+[w[1]-w[0]]
# price held for the delay itself: K = c D' (bits x hops). Condition D/D' >= 1 + c
for name,c in {"held bits, c=2log2 n":lambda x:2*L(x),"held bits, c=log2 n":L}.items():
    w=[solve(lambda x:D(x,k)-D(x,k+1)*(1+c(x)),lo=1) for k in (2,3)]; R[name]=w+[w[1]-w[0]]
for k,v in R.items(): print(f"{k:28s} three from 1e{v[0]:.1f} to 1e{v[1]:.1f}: {v[2]:.1f} decades")
# directions selected on very large rings at theta=1, separate hops, ideal volumes
big={}
for x in (6,9,12,20,40,80,122,185):
    k=1
    while D(x,k,False)-D(x,k+1,False)>=2*L(x): k+=1
    big[x]=k
print("directions at n=10^x:",big)
json.dump(dict(windows_log10=R,large_n=big),open("readings.json","w"),indent=1)
