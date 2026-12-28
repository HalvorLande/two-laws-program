from pathlib import Path
from fractions import Fraction as F
import json, os, math
root=Path(os.environ.get('TARGETS',Path.home()/'two-laws-program/verification/next_targets'))
out={}
for msg,name in [(1,'rival34'),(2,'rival34b')]:
    data=json.loads((root/'direction_count'/('results_'+name+'.json')).read_text())
    wins=[]
    for r in data:
        n=r['n']
        assert all(n%d for d in range(2,math.isqrt(n)+1))
        h=r['hist'][0]
        c=((n-1)**2-1).bit_length()
        k=c+(n-1).bit_length()
        d,s=h['D'][2:]
        a=h['rival']
        if msg*(d-a)>=k and c*(d-a)>k*(d-s):
            assert msg*(a-1)<c
            wins.append(dict(n=n,u=h['u'],diameter=a,cost=c,max_gain=msg*(a-1)))
    out[name]=dict(tested=len(data),wins=wins)
for q in (1,2):
    p=math.prod(1-F(q,2**k) for k in range(3,15))
    lower=p*(1-F(q,2**14))
    assert lower>0
    out['miss_'+str(q)]=[float(lower),float(p)]
print(json.dumps(out,indent=2))
