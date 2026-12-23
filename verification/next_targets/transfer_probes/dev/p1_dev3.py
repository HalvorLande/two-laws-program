import time, statistics as st
from multiprocessing import Pool
from p1_lib import *
S=312000
G=lambda s:torch.Generator().manual_seed(S+s)
def job(a):
    kind,K,arg,steps,wd=a; t=time.time()
    if kind=="many": tasks=[make_many(K,*arg,G(s)) for s in range(12)]
    else: tasks=[make_task(K,round(2**K*arg),kind,G(s)) for s in range(16)]
    o,c=train(K,tasks,"mlp",steps=steps,wd=wd,seed=S)
    f=lambda k:st.mean(float(r[k] or 0) for r in o)
    return f"{a} {time.time()-t:.0f}s train {f('train'):.3f} exact {f('exact'):.2f} unseen {f('unseen'):.4f} hid_swap {f('hid_swap'):.3f} hid_rule {f('hid_rule'):.3f} curve {[round(float(x),3) for x in c.mean(1)[::max(1,len(c)//8)]]}"
if __name__=="__main__":
    J=[("many",7,(8,8,.7),3000,.1),("many",7,(24,8,.7),3000,.1),("many",7,(48,8,.7),3000,.1),("many",7,(24,8,.7),15000,1.),
       ("both",6,.7,20000,.1),("both",6,.7,20000,1.),("one",6,.7,20000,1.),("both",7,.5,3000,1.),("random",9,.75,3000,.1),("random",9,.9,3000,.1)]
    with Pool(3) as p:
        for r in p.imap(job,J): print(r,flush=True)
