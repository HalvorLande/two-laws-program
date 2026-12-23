"""Independent check of greedy.c and mean.c: plain bitset search over every shift, no unit symmetry, no covering test."""
import json, subprocess, sys
from functools import lru_cache
def balls(n, S):
    full=(1<<n)-1; seen=1; out=[1]
    while seen!=full:
        o=seen
        for s in S: seen|=(o<<s)|(o>>(n-s))|(o>>s)|(o<<(n-s))
        seen&=full; out.append(seen.bit_count())
    return out
def score(n,S,mean):
    b=balls(n,S)
    return sum(n-x for x in b) if mean else len(b)-1
def tree(n,kmax,mean):
    level={((1,),(score(n,(1,),mean),))}
    for _ in range(kmax-1):
        new=set()
        for S,D in level:
            sc={e:val(n,tuple(sorted(S+(e,))),mean) for e in range(2,n//2+1) if e not in S}
            b=min(sc.values())
            new|={(tuple(sorted(S+(e,))),D+(b,)) for e,v in sc.items() if v==b}
        level=new
    return sorted({D for _,D in level})
@lru_cache(None)
def val(n,S,mean): return score(n,S,mean)
if __name__=="__main__":
    import os; BIG=[625,1009,1536,2003]; here=os.path.dirname(os.path.abspath(__file__)); bad=0; done=0
    for n in list(range(14,90))+[101,120,128,144,151,180,211]+BIG:
        for mean in (0,1) if n<400 else (0,):
            val.cache_clear(); want=tree(n,4,mean)
            cmd=[here+"/mean",str(n),"4","0","1"] if mean else [here+"/greedy",str(n),"4","1000000","1"]
            r=json.loads(subprocess.check_output(cmd)); got=sorted({tuple(p if mean else p[0]) for p in r["paths"]})
            if r["sampled"]: got_ok=set(got)<=set(want)
            else: got_ok=got==want
            done+=1
            if not got_ok: bad+=1; print("MISMATCH",n,mean,want,got,r["sampled"])
    print(json.dumps(dict(compared=done,mismatches=bad)))
