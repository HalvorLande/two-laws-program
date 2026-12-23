import time, statistics as st, sys
from multiprocessing import Pool
from p2_lib import *
CON=[("small keep","all"),("small break","all"),("small break","half"),("small keep","double")]
def job(a):
    kind,w,K,H,steps,wd=a; S=3 if K==4 else 4;t=time.time();out=[]
    for fm in ("all","half","double"):
        cs=[c for c in CON if c[1]==fm]; As=[];cl=[];tag=[]
        for c in cs:
            for s in range(S):
                A,k=make_set(K,c[0],fm,310000+s);As.append(A);cl.append(k);tag.append(c)
        o,_=train2(As,w,kind,H=H,seed=310000+w,steps=steps,wd=wd,every=1000)
        for c in cs:
            q=[r for r,x in zip(o,tag) if x==c];k=[x for x,y in zip(cl,tag) if y==c]
            out.append(f"  {c[0]:15s}{c[1]:7s} classes {k[0]} acc "+" ".join(f"{r['acc']:.3f}" for r in q)+f" hid {st.mean(r['hid_erank'] for r in q):.2f} pr {st.mean(r['hid_pr'] for r in q):.2f}  rank {[target_rank(A) for A,x in zip(As,tag) if x==c]}")
    return f"{a} {time.time()-t:.0f}s\n"+"\n".join(out)
def dial(l2):
    t=time.time();K=3;eps=[0,.003,.01,.03,.1,.3,1.];S=6;A,_=make_set(K,"base+edge","all",0);n=8
    As=[];qw=[];tag=[]
    for e in eps:
        for s in range(S):
            As.append(A);q=torch.ones(4*n);q[3*n:]=e;qw.append(q);tag.append(e)
    _,L=train2(As,4,"real",seed=310000,steps=4000,wd=0.,l2=l2,qweight=torch.stack(qw),every=2000)
    fr=signed(K);ix={p:i for i,p in enumerate(fr)};c=tuple(7-s for s in range(8));par=torch.tensor([ix[comp(p,c)] for p in fr])
    dep=A[:,3]!=A[par][:,3]
    P=torch.softmax(L,-1)[:,:,3];g=P.gather(-1,A[None,:,3,:,None].expand(len(As),-1,-1,-1))[...,0]
    r=[];base=(L[:,:,:3].argmax(-1)==A[None,:,:3]).float().mean((1,2,3))
    for e in eps:
        m=[i for i,x in enumerate(tag) if x==e]; v=[g[i][dep] for i in m]
        r.append(f"  eps{e}: p(correct) per net "+" ".join(f"{x.mean():.2f}" for x in v)+f" | share of queries in (.6,.9) {torch.cat(v).gt(.6).logical_and(torch.cat(v).lt(.9)).float().mean():.2f} other-gen acc {base[m].mean():.3f}")
    return f"dial l2 {l2} {time.time()-t:.0f}s\n"+"\n".join(r)
def go(a): return dial(a[1]) if a[0]=="dial" else job(a[1:])
if __name__=="__main__":
    J=[("dial",x) for x in(1e-5,1e-4,1e-3)]+[("t","real",16,3,64,3000,.01),("t","real",16,3,64,3000,1.),("t","real",1,3,256,3000,.01),("t","real",1,3,64,9000,.01),("t","bit",6,3,64,9000,.01),("t","bit",10,3,64,3000,.01)]
    J+=[("t","real",w,4,64,3000,.01) for w in(2,3,4)]
    with Pool(3) as p:
        for r in p.imap(go,J): print(r,flush=True)
