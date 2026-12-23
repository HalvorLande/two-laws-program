import time, statistics as st
from multiprocessing import Pool
from p2_lib import *
CON=[("small keep","all"),("small break","all"),("small break","half"),("small keep","double"),("base+antipodal","all"),("base+edge","all")]
def job(a):
    kind,w,K=a; S=4;t=time.time();out=[]
    for fm in ("all","half","double"):   # equal frame counts are batched together
        cs=[c for c in CON if c[1]==fm]; As=[];cl=[];tag=[]
        for c in cs:
            for s in range(S):
                A,k=make_set(K,c[0],fm,310000+s);As.append(A);cl.append(k);tag.append(c)
        o,_=train2(As,w,kind,seed=310000+w,steps=3000)
        for c in cs:
            q=[r for r,x in zip(o,tag) if x==c];k=[x for x,y in zip(cl,tag) if y==c]
            out.append(f"  {c[0]:15s}{c[1]:7s} classes {k[0]} acc "+" ".join(f"{r['acc']:.3f}" for r in q)+f" hid {st.mean(r['hid_erank'] for r in q):.2f} out {st.mean(r['out_erank'] for r in q):.2f}")
    return f"{kind} w{w} K{K} {time.time()-t:.0f}s\n"+"\n".join(out)
if __name__=="__main__":
    with Pool(3) as p:
        for r in p.imap(job,[("real",w,3) for w in(1,2,3,4,6)]+[("bit",w,3) for w in(5,6,7,8)]): print(r,flush=True)
