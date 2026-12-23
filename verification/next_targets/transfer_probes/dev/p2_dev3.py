import time, statistics as st, sys
from multiprocessing import Pool
from p2_lib import *
CON=[("small keep","half"),("small break","half"),("small keep","double"),("small break","all"),("large keep","half"),("large break","half"),("large keep","double"),("large break","all")]
def job(a):
    kind,w,K,H,steps,batch,cons=a; S=3;t=time.time();out=[]
    for fms in (("half",),("double","all")):
        cs=[CON[c] for c in cons if CON[c][1] in fms]; As=[];cl=[];tag=[]
        for c in cs:
            for s in range(S):
                A,k=make_set(K,c[0],c[1],310000+s);As.append(A);cl.append(k);tag.append(c)
        o,_=train2(As,w,kind,H=H,seed=310000+w,steps=steps,batch=batch,every=1000)
        for c in cs:
            q=[r for r,x in zip(o,tag) if x==c];k=[x for x,y in zip(cl,tag) if y==c]
            out.append(f"  {c[0]:12s}{c[1]:7s} classes {k[0]} acc "+" ".join(f"{r['acc']:.3f}" for r in q)+f" hid {st.mean(r['hid_erank'] for r in q):.2f}")
    return f"{a} {time.time()-t:.0f}s\n"+"\n".join(out)
if __name__=="__main__":
    J=[("real",w,3,H,3000,1536,range(8)) for H in(16,32) for w in(2,3,4,5,6,8)]+[("bit",w,3,64,3000,1536,range(8)) for w in(5,12)]
    J+=[("real",w,4,H,3000,3072,range(4)) for H in(128,) for w in(6,10,16)]
    with Pool(3) as p:
        for r in p.imap(job,J): print(r,flush=True)
