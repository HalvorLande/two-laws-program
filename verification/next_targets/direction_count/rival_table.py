"""Best shift against an actual order-sensitive call, same history. Ratio G/K at theta=1."""
import json
from analyze import *
for w,extra in (("rival23",lambda n:1),("rival34b",lambda n:ceil(log2(n))),("rival34",lambda n:ceil(log2(n)))):
    R=json.load(open(f"{H}/results_{w}.json"))
    k=2 if w=="rival23" else 3
    for rec in REC:
        for m in (1,2):
            win=only=both=0; rows=[]
            for r in R:
                n=r["n"]; c=REC[rec](n); h=r["hist"][0]; D=h["D"]
                a=m*(D[k-1]-D[k])/c; b=m*(D[k-1]-h["rival"])/(c+extra(n)); rows.append((n,D[k-1],D[k],h["rival"],round(a,2),round(b,2)))
                win+=b>=1 and b>a; only+=b>=1>a
            print(w,rec,m,f"rival wins {win}/{len(R)}",wilson(win,len(R)),f"and is the only sufficient offer in {only}")
            if k==3 and (m==1)==(w=="rival34") and rec=="hop": print("   n, D3, best shift, rival, G/K shift, G/K rival:",*rows,sep="\n     ")
