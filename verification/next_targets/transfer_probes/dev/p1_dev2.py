import time, statistics as st
from multiprocessing import Pool
from p1_lib import *
S=311000
def job(a):
    K,arm,fr,learner,H=a; n=2**K; ms=[round(n*f) for f in fr]; tasks=[];meta=[]
    for m in ms:
        for s in range(16): tasks.append(make_task(K,m,arm,torch.Generator().manual_seed(S+1000*m+s)));meta.append(m)
    t=time.time();o,_=train(K,tasks,learner,H=H,seed=S,lr=3e-3 if learner!="linear" else 3e-2,wd=.1 if learner!="linear" else 0.)
    L=[f"{learner}{H} {arm} K{K} {time.time()-t:.0f}s"]
    for m in ms:
        q=[r for r,x in zip(o,meta) if x==m];f=lambda k:st.mean(float(r[k]) for r in q)
        d=[sum(r['err_by_dist'][i][0]*(r['err_by_dist'][i][1] or 0) for r in q)/max(1,sum(r['err_by_dist'][i][0] for r in q)) for i in range(4)]
        L.append(f"  m{m} ({m/n:.2f}) train {f('train'):.3f} exact {f('exact'):.2f} unseen {f('unseen'):.4f} b_ok {f('b_ok'):.2f} b_rule {f('b_rule'):.2f} a_ok {f('a_ok'):.2f} err by dist {[round(x,3) for x in d]} tfit {st.median(r['t_fit'] for r in q)}")
    return "\n".join(L)
if __name__=="__main__":
    J=[(7,arm,(.3,.5,.7,.9),"mlp",128) for arm in("rigid","none","one","both","random")]+[(K,"random",(.3,.5,.7,.9),"mlp",128) for K in(5,6,8)]+[(7,"both",(.3,.5,.7,.9),"mlp",512),(7,"one",(.5,.9),"lookup",128),(7,"rigid",(.5,.9),"lookup",128),(7,"both",(.5,.9),"linear",128)]
    with Pool(3) as p:
        for r in p.imap(job,J): print(r,flush=True)
