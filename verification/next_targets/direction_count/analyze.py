"""Turn the scan results into windows. python3 analyze.py  -> prints tables, writes summary.json"""
import json, math, os
from math import comb, log2, ceil
H=os.path.dirname(os.path.abspath(__file__))
def load(w):
    p=f"{H}/results_{w}.json"; return [r for r in json.load(open(p)) if "paths" in r] if os.path.exists(p) else []
hop=lambda n: ceil(2*log2(n-1)); shift=lambda n: ceil(log2(n-1))
REC={"hop":hop,"shift":shift}
def prime(n): return n>1 and all(n%p for p in range(2,int(n**.5)+1))
def vol(k,r): return sum(2**j*comb(k,j)*comb(r,j) for j in range(min(k,r)+1))
def rho(n,k):
    lo,hi=0,1
    while vol(k,hi)<n: hi*=2
    while lo<hi:
        m=(lo+hi)//2
        if vol(k,m)<n: lo=m+1
        else: hi=m
    return lo
def stop(D,tau):
    k=1
    while k<len(D) and D[k-1]-D[k]>=tau-1e-12: k+=1
    return k                       # len(D) means "at least len(D)"
def counts(r,tau): return {stop(p[0],tau) for p in r["paths"]}
def share(rows,rec,m,th,k):
    """share of n on which histories pass k (>k), ties split counted half"""
    s=0
    for r in rows:
        c=counts(r,th*REC[rec](r["n"])/m); a=[x>k for x in c]; s+=1 if all(a) else .5 if any(a) else 0
    return s/len(rows)
def wilson(x,n,z=1.96):
    p=x/n; d=1+z*z/n; c=(p+z*z/2/n)/d; h=z*math.sqrt(p*(1-p)/n+z*z/4/n/n)/d; return round(c-h,3),round(c+h,3)
def binned(rows,width=.05):
    b={}
    for r in rows: b.setdefault(math.floor(math.log10(r["n"])/width+1e-9),[]).append(r)
    return [(10**((i+.5)*width),v) for i,v in sorted(b.items())]
def cross(rows,rec,m,th,k,width):
    """first size after which the binned share stays >= 1/2; None if not bracketed by data"""
    s=[(x,share(v,rec,m,th,k)) for x,v in binned(rows,width)]
    if not s or s[-1][1]<.5 or s[0][1]>=.5: return None
    i=max(j for j,(x,y) in enumerate(s) if y<.5); (x0,y0),(x1,y1)=s[i],s[i+1]
    return math.exp(math.log(x0)+(0.5-y0)/(y1-y0)*(math.log(x1)-math.log(x0)))
G={1:1,2:1,3:1.11,4:1.21,5:1.25}
def smooth(n,k): return G[k]*(math.factorial(k)*n/2**k)**(1/k)-.5
def formula(rec,m,th,k):
    a=2 if rec=="hop" else 1; x=0.7
    while smooth(10**x,k)-smooth(10**x,k+1)<th*(a*x*log2(10)+.5)/m: x+=.001   # +1/2 is the mean effect of rounding c up
    return 10**x
if __name__=="__main__":
    S,L=load("small"),load("large"); out={}
    pub={503:(2,2,2),1009:(2,3,3),2003:(2,3,3),3001:(3,3,3),4001:(3,3,3)}
    by={r["n"]:r for r in S}
    ok=all([counts(by[n],hop(n)),counts(by[n],shift(n)),counts(by[n],hop(n)/2)]==[{x} for x in v] for n,v in pub.items())
    print("published table reproduced, all ties:",ok)
    print("flagged small:",sum(r["sampled"] for r in S),"flagged large:",sum(r["sampled"] for r in L),"of",len(L))
    A=S+L
    for th in (.25,.5,1,2,4):
        for rec in REC:
            for m in (1,2):
                row={}
                for k in (1,2,3):
                    c=cross(S,rec,m,th,k,.05) or cross(A,rec,m,th,k,.1); row[f"{k}->{k+1}"]=(c and round(c),round(formula(rec,m,th,k)) )
                out[f"theta={th} {rec} m={m}"]=row; print(th,rec,m,row)
    # exact edges among all n<=6000 and fraction table near crossovers, theta=1
    for rec in REC:
        for m in (1,2):
            for k in (1,2,3):
                T=lambda r: {x>k for x in counts(r,REC[rec](r["n"])/m)}
                R=S if (rec,m,k)!=("hop",1,3) else L
                R=S if k<3 else (S if (rec,m)==("shift",2) else L)
                if not R: continue
                first=min((r["n"] for r in R if True in T(r)),default=None); last=max((r["n"] for r in R if False in T(r)),default=None)
                Z=[r for r in R if first and last and first<=r["n"]<=last]
                if Z:
                    y=sum(T(r)=={True} for r in Z); no=sum(T(r)=={False} for r in Z); sp=len(Z)-y-no
                    print(f"{rec} m={m} {k}->{k+1}: first n with a history past {k}: {first}; last n with a history stuck: {last}; tested in zone {len(Z)}: all pass {y}, none {no}, ties split {sp}")
                    out[f"edge {rec} m={m} {k}->{k+1}"]=dict(first=first,last=last,tested=len(Z),all_pass=y,none=no,split=sp)
    json.dump(out,open(H+"/summary.json","w"),indent=1)
