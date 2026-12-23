"""Run one scan of PLAN.md with at most `threads` processes. python3 scan.py {small|large|dense|five|mean|rival34|rival34b|rival23} [threads]"""
import json, math, os, random, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__))
def prime(n): return n>1 and all(n%p for p in range(2,int(n**.5)+1))
def run(*a): return json.loads(subprocess.check_output([H+"/"+a[0],*map(str,a[1:])]))
def pick(rng,lo,hi,ok):
    while True:
        n=int(math.exp(rng.uniform(math.log(lo),math.log(hi))))
        if ok(n): return n
def bins(lo,hi,b): e=[lo*(hi/lo)**(i/b) for i in range(b+1)]; return list(zip(e,e[1:]))
def hop(n): return math.ceil(2*math.log2(n-1))
def shift(n): return math.ceil(math.log2(n-1))
def rival34(n,tries=100):
    r=run("greedy",n,4,60,1)
    out=[]
    for D,cnt,S in r["paths"]:
        v=run("rivals",n,n,tries,1,*S[:3]); out.append(dict(D=D,S=S,rival=v["best"],u=v["u"],least_ecc0=v["least_ecc0"]))
        break            # one representative history, the most common path is not singled out
    return dict(n=n,sampled=r["sampled"],paths=r["paths"],hist=out)
def rival34b(n): return rival34(n,400)
def rival23(n):
    r=run("greedy",n,3,1000000,1); out=[]
    for D,cnt,S in r["paths"]:
        v=run("rivals",n,2,0,1,*S[:2]); out.append(dict(D=D,S=S,rival=v["best"],u=v["u"],a=v["a"]))
    return dict(n=n,paths=r["paths"],hist=out)
def jobs(w):
    if w=="small": return [("greedy",n,4,1000000,1) for n in range(5,6001)]
    if w=="large":
        g=random.Random(20261223); return [("greedy",pick(g,a,b,(prime if i<6 else lambda n:not prime(n))),4,60,1) for a,b in bins(1e4,6e5,16) for i in range(12)]
    if w=="dense":
        g=random.Random(20261228); return [("greedy",pick(g,a,b,(prime if i<30 else lambda n:not prime(n))),4,300,1) for a,b in ((2.4e4,4.8e4),(2.6e5,3.7e5)) for i in range(60)]
    if w=="five":
        g=random.Random(20261224); return [("greedy",pick(g,5e4,1e6,lambda n:True),5,12,1) for _ in range(24)]
    if w=="mean":
        g=random.Random(20261225); ns=[pick(g,a,b,lambda n:True) for a,b in bins(3e3,2e6,12) for _ in range(6)]; return [("mean",n,4,int(n>=3e4),1) for n in ns]
    if w=="rival34":
        g=random.Random(20261226); return [(rival34,pick(g,1.5e5,1e6,prime)) for _ in range(12)]
    if w=="rival34b":
        g=random.Random(20261229); return [(rival34b,pick(g,2e4,5e4,prime)) for _ in range(24)]
    if w=="rival23":
        g=random.Random(20261227); return [(rival23,4*g.randint(375,1500)) for _ in range(60)]
if __name__=="__main__":
    w=sys.argv[1]; th=int(sys.argv[2]) if len(sys.argv)>2 else 3; J=jobs(w); t=time.time()
    J.sort(key=lambda j:-j[1])
    f=lambda j: j[0](*j[1:]) if callable(j[0]) else run(*j)
    with ThreadPoolExecutor(th) as ex: out=list(ex.map(f,J))
    out.sort(key=lambda r:r["n"])
    with open(f"{H}/results_{w}.json","w") as fh: fh.write("[\n"+",\n".join(json.dumps(r,separators=(",",":")) for r in out)+"\n]\n")
    print(w,len(out),"n in",round(time.time()-t),"s; flagged",sum(bool(r.get("sampled")) for r in out))
