"""Probe 2, no training: which generator sets force how many distinguishable frames? Exact enumeration.
The receiver's frame pi is one of the 2^K K! signed permutations. A query (f, s) returns pi f pi^-1 (s). Two frames are the same
latent state when every query agrees. Scrambling a set by h, f -> h f h^-1, keeps the group, its order and all cycle types."""
import itertools, math, random
def comp(p,q): return tuple(p[i] for i in q)
def inv(p):
    r=[0]*len(p)
    for i,x in enumerate(p): r[x]=i
    return tuple(r)
def signed(K):
    out=[]
    for pm in itertools.permutations(range(K)):
        for fl in range(2**K):
            out.append(tuple(sum((((s>>pm[i])&1)^((fl>>i)&1))<<i for i in range(K)) for s in range(2**K)))
    return out
def order(gens,cap=10**5):
    e=tuple(range(len(gens[0])));seen={e};fr=[e]
    while fr:
        nx=[]
        for c in fr:
            for g in gens:
                y=comp(g,c)
                if y not in seen: seen.add(y);nx.append(y)
        if len(seen)>cap: return None
        fr=nx
    return len(seen)
def base(K):
    """flip of bit 0, cyclic shift of bits, swap of bits 0 and 1: these generate all signed permutations (K>=2)."""
    n=2**K;fl=tuple(s^1 for s in range(n));cy=tuple(((s<<1)|(s>>(K-1)))&(n-1) for s in range(n))
    sw=tuple((s&~3)|((s&1)<<1)|((s>>1)&1) for s in range(n));return [fl,cy,sw]
def transp(n,a,b):
    p=list(range(n));p[a],p[b]=b,a;return tuple(p)
def commutes(p): n=len(p);return all(p[n-1-i]==n-1-p[i] for i in range(n))
def rand_h(K,rng,keep):
    """random relabelling of states; keep=True commutes with global complement, keep=False is unrestricted."""
    n=2**K
    if not keep: h=list(range(n));rng.shuffle(h);return tuple(h)
    reps=list(range(n//2));rng.shuffle(reps);h=[0]*n
    for i,r in enumerate(reps):
        x=r if rng.random()<.5 else n-1-r;h[i]=x;h[n-1-i]=n-1-x
    return tuple(h)
def gens(K,name,rng):
    """sets have four generators each, so the number of queries is matched."""
    n=2**K;F=base(K);red=comp(F[0],F[1]);anti=transp(n,0,n-1);edge=transp(n,0,1)
    scr=lambda G,keep:[comp(comp(h,g),inv(h)) for h in [rand_h(K,rng,keep)] for g in G]
    if name=="base": return F+[red]
    if name=="base+antipodal": return F+[anti]
    if name=="base+edge": return F+[edge]
    if name=="small keep": return scr(F+[red],True)
    if name=="small break": return scr(F+[red],False)
    if name=="large keep": return scr(F+[anti],True)
    if name=="large break": return scr(F+[anti],False)
    raise KeyError(name)
NAMES=["base","base+antipodal","base+edge","small keep","small break","large keep","large break"]
def table(frames,G):
    """answers[frame][gen][state] = pi g pi^-1 (state)"""
    return [[comp(comp(p,g),inv(p)) for g in G] for p in frames]
if __name__=="__main__":
    for K in (2,3,4):
        fr=signed(K);print("K",K,"frames",len(fr))
        for nm in NAMES:
            res=set()
            for s in range(5 if K<4 else 3):
                G=gens(K,nm,random.Random(310000+s));cl=len({tuple(map(tuple,t)) for t in table(fr,G)})
                res.add((cl,order(G,50000 if K<4 else 3000),all(map(commutes,G))))
            print(f"  {nm:16s} (classes, order, all commute with complement): {sorted(res,key=str)}",flush=True)
