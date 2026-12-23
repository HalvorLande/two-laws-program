"""Directions selected when the average delay replaces the worst delay. Gain = fall in mean distance over the n-1 other stations."""
from analyze import *
M=load('mean')
for rec in REC:
    for m in (1,2):
        print(rec,m,end=': ')
        for x,v in binned(M,.2353):
            a=[{stop([d/(r['n']-1) for d in p],REC[rec](r['n'])/m) for p in r['paths']} for r in v]
            print(f"{x:.0f}:"+"/".join(str(sum(c=={k} for c in a)) for k in (1,2,3,4))+f"+{sum(len(c)>1 for c in a)}",end='  ')
        print()
def ideal(n,k):
    s=0;c=1;r=0
    while c<n:
        r+=1;v=min(vol(k,r),n);s+=r*(v-c);c=v
    return s/(n-1)
print("mean / ideal mean:",{k:[round(p[k-1]/(r['n']-1)/ideal(r['n'],k),3) for r in M[::9] for p in r['paths'][:1]] for k in (2,3,4)})
# volume certificate that exact/heuristic best cannot do better: least n at which an ideal mean allows step 4
for rec in REC:
    print(rec,[ (r['n'], round((r['paths'][0][2]-r['paths'][0][3])/(r['n']-1)/REC[rec](r['n']),3)) for r in M if r['n']>2e4][::3])
