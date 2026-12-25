"""S11 T11. Independent scope audit using paper statements, plus a read-only T10 replay."""
import csv
import io
import re
import runpy
from contextlib import redirect_stdout
from itertools import product
from math import sqrt,pi,log
from pathlib import Path
from collections import Counter

ROOT=Path(__file__).resolve().parents[2]
P=ROOT/'papers'/'physics'
# Per-row scope. No category below certifies a model of the premises.
scope={
'formal': 'told open odds U C 1 2 3 19 X moves S answer relative whole pasts throat order price ends arrow sharp shrink',
'geometry': 'edge P D J Z G T 5 6 7 flow 7b M reach 16 size',
'values read back': 'H rel cone 8 J2 still',
'regime not supplied': 'quarter 9 13 20 both pair first next drift dark 15 pace down spots ratio tilt hot fill kept 18a 18b awake engine inside magnets sides',
'conditional projections': 'balance even 17 force faint hole',
'kernel needed': 'form',
'UV open': 'jitter',
}


def row_audit():
    with (P/'row_map.csv').open(encoding='utf8') as f:
        names=[r['row'] for r in csv.DictReader(f,delimiter=';')]
    labels=[k for ids in scope.values() for k in ids.split()]
    assert Counter(labels)==Counter(names) and len(set(labels))==79
    data={}
    for path in sorted(P.glob('physics_[1-4]_*.tex')):
        for k,statement,basis in re.findall(
                r'\\begin{result}\{([^}]+)\}(.*?)\\basis([^\n]*)',path.read_text(encoding='utf8'),re.S):
            assert k not in data and statement.strip()
            data[k]=(statement.strip(),basis)
    assert set(names)==set(data)
    assert all(s in data[k][0] for k,s in [('dark','without end'),('T','size of the room'),
                      ('J2','massless'),('fill','heat'),('kept','without end')])
    print("canonical facts",Counter(('condE' in x,'condL' in x) for _,x in data.values()))
    print("scope", {k:len(v.split()) for k,v in scope.items()})
    with redirect_stdout(io.StringIO()):
        mod=load_audit()
    class Tracer(dict):
        def __init__(self,x):
            super().__init__(x)
            self.read=set()
        def __getitem__(self,k):
            self.read.add(k)
            return super().__getitem__(k)
    reads={}
    for k,(f,_,_) in mod['T'].items():
        reads[k]=set()
        for x in mod['grid']:
            obj=Tracer(x)
            assert f(obj)!='F'
            reads[k]|=obj.read
    for field in ('electron','S','families','electric','light_kinds'):
        print(field, sorted(k for k in reads if field in reads[k]))
    assert all(not (r & {'electron','S','families'}) for r in reads.values())
    assert {w['light_kinds'] for w in mod['grid']}=={118}
    assert {round((w['electric']/mod['E'])**2,2) for w in mod['grid']}=={.25,1.,4.}
    # Dirac normalizations are irrelevant for a zero tensor. Integer Cartan basis.
    def trace(family):
        w=family.copy()
        w[:,0]*=2
        w[:,1]*=2*sqrt(3)
        w[:,2]*=2
        w[:,3]*=6
        rows=[[round(float(v)) for v in r] for r in w]
        assert all(abs(v-i)<1e-7 for r,s in zip(w,rows) for v,i in zip(r,s))
        return [sum(r[i]*r[j]*r[k] for r in rows) for i,j,k in product(range(4),repeat=3)]
    assert all(not any(trace(mod['family'](n))) for n in range(1,7))
    assert any(trace(mod['family'](1,('e',))))


def load_audit():
    path=ROOT/'verification/probes_opus/s11_t010_79_row_audit.py'
    # Partner exits on success. Read its globals at the final exit.
    try:
        ns=runpy.run_path(str(path),run_name='t10')
    except SystemExit as exc:
        assert exc.code==0
        last=exc.__traceback__
        while last.tb_next:
            last=last.tb_next
        ns=last.tb_frame.f_globals
    assert not ns['FAILED']
    return ns


def consequences():
    # Counterfactual fixed-angle matching assumption, as distinct from frozen rows.
    k=log(1.220890e19/91.1876)/(2*pi)
    for scale in (.5,1.,2.):
        print("alpha(MZ) ratio",scale,"one-loop hypercharge window",
              [n for n in range(1,7) if 98.4/scale-k*(20*n/9+1/6)>1])
    assert 98.4/2-k*(20*6/9+1/6)<0
    print("electron mL in small cell",.000510999/1.220890e19*sqrt(1e14/pi))
    # Six axis eigenstates, qubit binary test along the difference vector.
    states=[tuple(s*int(i==j) for i in range(3)) for j,s in product(range(3),(-1,1))]
    smallest=min(.5+sqrt(sum((a-b)**2 for a,b in zip(x,y)))/4
                 for x in states for y in states if x!=y)
    assert len(states)>2**2 and smallest>.85
    print("pairwise worst success",smallest)


if __name__=='__main__':
    row_audit()
    consequences()
