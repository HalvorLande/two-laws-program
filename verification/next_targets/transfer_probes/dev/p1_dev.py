import torch, time, sys, statistics as st
from multiprocessing import Pool
from p1_lib import *
S=310000
def job(a):
    lr,wd,init,K,ms,learner,arm=a
    tasks=[];meta=[]
    for m in ms:
        for s in range(12):
            tasks.append(make_task(K,m,arm,torch.Generator().manual_seed(S+1000*m+s)));meta.append(m)
    t=time.time();o,c=train(K,tasks,learner,lr=lr,wd=wd,init=init,seed=S)
    L=[f"{learner} {arm} lr{lr} wd{wd} init{init} K{K} {time.time()-t:.0f}s"]
    for m in ms:
        q=[r for r,mm in zip(o,meta) if mm==m]; f=lambda k:st.mean(float(r[k]) for r in q)
        z=[r["at_fit"] for r in q if r["t_fit"]>=0]
        L.append(f"  m{m} exact {f('exact'):.2f} unseen {f('unseen'):.2f} atfit {st.mean(z) if z else -1:.2f} tfit {st.median(r['t_fit'] for r in q)} tgen {sorted(r['t_gen'] for r in q)[::3]} bayes {st.mean(bayes_rigid(K,t['mask']) for t,mm in zip(tasks,meta) if mm==m):.2f}")
    return "\n".join(L)
if __name__=="__main__":
    J=[(lr,wd,i,K,ms,"mlp","rigid") for lr,wd,i in [(3e-3,.1,1),(3e-3,1.,1),(1e-3,.1,1),(3e-3,1.,4)] for K,ms in [(5,(4,6,8,12)),(5,(16,24)),(8,(6,8,12,16)),(8,(24,48))]]
    J+=[(3e-2,0.,1,K,(4,6,8,12,16,24),l,"rigid") for l in("linear","select") for K in(5,8)]
    with Pool(3) as p:
        for r in p.imap(job,J): print(r,flush=True)
