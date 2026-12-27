"""S23 T8. Stop at first witness instead of classifying all components.
For a deterministic finite graph, exhausting all vertices certifies extinction.
A revisit on the current path certifies a reachable cycle immediately.
"""
import random

def advance(x,k,A,B):
    if x<3:
        x,k=small.get((x,k),(x,k))
    elif k&3==3:
        x,k=x+1,k//4*8
    elif k&7==0:
        x,k=x-1,k//8*4+3
    h=(k*A+B)% (1<<x)
    return x,h^(h>>(x//2+1))


small={(0,0):(1,0),(1,0):(0,0),(1,1):(2,0),(2,0):(1,1),(2,3):(3,0)}


def inspect(rule,X,limit):
    A,B,C,D=rule
    done=set()
    live={}
    todo=[(0,0)]
    while todo:
        x,k=todo.pop()
        if x<0:
            del live[k]
            done.add(k)
            continue
        if x>=X:
            continue
        key=(1<<x)+k
        if key in done:
            continue
        if key in live:
            return 'loop',len(live)-live[key]
        if len(done)+len(live)>=limit:
            return 'limit',limit
        live[key]=len(live)
        todo.append((-1,key))
        if x>=13 and k&3 in (1,2) and (k>>3)&1023<16:
            h=((k^(k>>1))*C+D)%(1<<x)
            todo.append((x,h^(h>>(x//2+1))))
        todo.append(advance(x,k,A,B))
    return 'ends',len(done)


def sample(seed):
    rng=random.Random(7000+seed)
    count=0
    loops=[]
    for i in range(5000):
        rule=tuple(rng.getrandbits(64)|1 for _ in range(4))
        x=k=0
        while x<34:
            x,k=advance(x,k,*rule[:2])
            if not x:
                break
        if x<34:
            continue
        count+=1
        kind,num=inspect(rule,34,300000)
        if kind=='limit':
            raise AssertionError('unknown fate')
        if kind=='loop':
            print(seed,i,'cycle length',num,'coefficients',rule)
            loops.append((i,num))
    return count,loops
import numpy as np

checks = []


def check(label, test):
    if not test:
        raise AssertionError(label)
    checks.append(label)
    print("[PASS]", label)


norm = np.linalg.norm
pi = np.pi
adj = lambda A: A.conj().T

expected = [(2462,[1254]),(2443,[3707]),(2458,[4774]),(2464,[1313,2230,2427])]
for seed,(size,indices) in enumerate(expected):
    count,cycles=sample(seed)
    check(f'free sample seed {seed}',count==size)
    check(f'cycle witnesses seed {seed}',[i for i,n in cycles]==indices)
check('T5 witness persists',inspect((50581,41589,74994299,9135345),124,300000)[0]=='loop')
print(f"{len(checks)}/{len(checks)} checks passed")
