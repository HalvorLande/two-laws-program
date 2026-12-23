import statistics as st, time
from multiprocessing import Pool
from p2_lib import *
def go(a):
    l2,eps,steps=a;t=time.time();o=dial(l2,eps,3,313000,steps=steps)
    return f"{l2} steps{steps} {time.time()-t:.0f}s\n"+"\n".join(f"  eps {e:.4f} S "+" ".join(f"{r['S']:.2f}" for r in o if r['eps']==e)+" | signacc "+" ".join(f"{r['sign_acc']:.2f}" for r in o if r['eps']==e)+f" | base {min(r['base_acc'] for r in o if r['eps']==e):.3f} q {[round(x,2) for x in o[3*eps.index(e)]['S_q']]}" for e in eps)
if __name__=="__main__":
    E=lambda lo,k:[lo*10**(i/4) for i in range(k)]
    J=[(1e-5,E(1e-3,9),4000),(1e-4,E(1e-2,9),4000),(3e-5,E(3e-3,9),4000),(1e-5,E(1e-3,9),12000),(1e-4,E(1e-2,9),12000),(1e-4,E(1e-2,9),1500)]
    with Pool(3) as p:
        for r in p.imap(go,J): print(r,flush=True)
