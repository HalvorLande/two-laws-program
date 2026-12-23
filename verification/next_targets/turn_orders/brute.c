// Exhaustive check A. Knowledge is computed by grouping histories; the criterion is only compared at the end.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64; typedef uint32_t u32;
typedef struct { u32 log; int ln; u32 cur; int cn; } St; // words: newest entry = lowest bit
static St push(St s,int x){ St t; t.log=(s.log<<1)|x; t.ln=s.ln+1;
  if(s.cn==0){t.cur=t.log;t.cn=t.ln;} else {t.cur=s.cur>>1;t.cn=s.cn-1;} return t; }
static int hd(u32 w,int n){ return n? (int)(w&1):0; }
// predicted mask of unknown events, constant `off` (3 is the claim), `tip` = last entry is seen
static u32 predict(u32 ord,int v,int M,int off,int tip){ u32 miss=0;
  for(int n=0;n<=M;n++){ int k=((ord>>n)&1)==(u32)v; if(tip&&n<M&&((ord>>(n+1))&1)==(u32)v)k=1;
    for(int t=n+1;t<=M;t++){u32 z=t+n+off; if((z&(z-1))==0 && ((ord>>t)&1)==(u32)v)k=1;}
    if(!k)miss|=1u<<n; } return miss; }
// calls as permutations or maps of up to 4 points
typedef struct {const char*name; int s; int A[4],B[4]; int perm; unsigned good;} Pair;
static Pair P[]={ {"constant maps",2,{0,0},{1,1},0,0}, {"S3 two transpositions",3,{1,0,2},{0,2,1},1,0},
  {"S3 transposition and 3-cycle",3,{1,0,2},{1,2,0},1,0}, {"A4 3-cycles, different cosets",4,{1,2,0,3},{1,3,2,0},1,0}, {"A4 3-cycles, same coset",4,{1,2,0,3},{0,3,1,2},1,0},
  {"Z4 commuting",4,{1,2,3,0},{2,3,0,1},1,0}, {"free words",0,{0},{0},1,0} };
#define NP 7
static u32 eff(Pair*p,u32 w,int k){ if(!p->s) return w; u32 r=0; for(int x=0;x<p->s;x++){int y=x; for(int i=0;i<k;i++) y=((w>>i)&1)?p->B[y]:p->A[y]; r|=y<<(2*x);} return r; }
// good distances d<=12, straight from the definition: A X B = B X A for every word X of length d-1
static void distances(Pair*p){ for(int d=1;d<=12;d++){int ok=1; for(u32 X=0;X<(1u<<(d-1))&&ok;X++) ok= eff(p,(X<<1)|(1u<<d),d+1)==eff(p,(X<<1)|1u,d+1); if(ok)p->good|=1u<<d;} }
int main(int c,char**v_){ int Mk=atoi(v_[1]),Mr=atoi(v_[2]); long bad=0,checked=0,c2=0,c4=0,ct=0,uneven=0;
  for(int i=0;i<NP;i++){distances(P+i);printf("{\"pair\":\"%s\",\"good_distances\":[",P[i].name);int f=1;for(int d=1;d<=12;d++)if(P[i].good>>d&1){printf(f?"%d":",%d",d);f=0;}printf("]}\n");}
  long rbad=0,rchk=0,rfail[NP]={0},abad=0,allbad=0;
  for(int M=1;M<=Mk;M++){ u32 H=1u<<(M+1); u64*tr=malloc(8*H);
    for(u32 h=0;h<H;h++){St s={0,0,0,0};u64 t=0;for(int i=0;i<=M;i++){int x=(h>>i)&1; u64 o=hd(s.log,s.ln)|hd(s.cur,s.cn)<<1|x<<2; t|=o<<(3*i); s=push(s,x);} tr[h]=t;}
    u32 cap=H*2; u64*key=malloc(8*cap); u32*rep=malloc(4*cap),*dif=malloc(4*cap),*cls=malloc(4*H),*stamp=calloc(cap,4); u32 now=0;
    for(u32 o=0;o<H;o++)for(int v=0;v<2;v++){ u64 mask=0; for(int i=0;i<=M;i++) if(((o>>i)&1)==(u32)v) mask|=7ull<<(3*i);
      now++; u32 used=0; static u32 lst[1<<15];
      for(u32 h=0;h<H;h++){u64 k=tr[h]&mask; u32 j=(u32)((k*0x9E3779B97F4A7C15ull)>>40)&(cap-1); while(stamp[j]==now&&key[j]!=k)j=(j+1)&(cap-1);
        if(stamp[j]!=now){stamp[j]=now;key[j]=k;rep[j]=h;dif[j]=0;lst[used++]=j;} else dif[j]|=h^rep[j]; cls[h]=j;}
      u32 miss=dif[lst[0]]; for(u32 a=1;a<used;a++) if(dif[lst[a]]!=miss)uneven++;
      checked++; bad+= miss!=predict(o,v,M,3,1); c2+=miss!=predict(o,v,M,2,1); c4+=miss!=predict(o,v,M,4,1); ct+=miss!=predict(o,v,M,3,0);
      if(M<=Mr){ static u32 seen[1<<20]; static int st2[1<<20]; static int nn=0; // per class and tally: one effect?
        for(int q=0;q<NP;q++){ int any=0,pany=0; for(int n=0;n<M;n++) for(int k=1;n+k<=M;k++){
          for(int told=0;told<2;told++){ nn++; int fail=0;
            for(u32 h=0;h<H&&!fail;h++){u32 w=(h>>n)&((1u<<k)-1); u32 t=told?__builtin_popcount(w):0; u32 id=cls[h]*16+t; u32 e=eff(P+q,w,k);
              if(st2[id]!=nn){st2[id]=nn;seen[id]=e;} else if(seen[id]!=e)fail=1;}
            u32 S=(miss>>n)&((1u<<k)-1); int pf=0,last=-1; 
            if(told){for(int i=0;i<k;i++)if(S>>i&1){if(last>=0&&!(P[q].good>>(i-last)&1))pf=1;last=i;} if(P[q].perm)rbad+=pf!=fail; any|=fail; pany|=pf; rfail[q]+=fail; rchk++;}
            else { // without the tally every single unknown call is a failure; longer batches are only checked for k=1
              if(k==1){abad+=(S!=0)!=fail; rchk++;} } } } allbad+=any!=pany; } }
    }
    printf("{\"M\":%d,\"orders\":%u,\"histories\":%u,\"disagree\":%ld}\n",M,H,H,bad); fflush(stdout);
    free(tr);free(key);free(rep);free(dif);free(cls);free(stamp); }
  printf("{\"knowledge_checks\":%ld,\"disagreements\":%ld,\"classes_with_uneven_knowledge\":%ld,\"control_off2\":%ld,\"control_off4\":%ld,\"control_no_tip\":%ld}\n",checked,bad,uneven,c2,c4,ct);
  printf("{\"replay_checks\":%ld,\"tally_disagreements\":%ld,\"all_batches_disagreements\":%ld,\"no_tally_disagreements\":%ld,\"tally_failures\":{",rchk,rbad,allbad,abad);
  for(int q=0;q<NP;q++)printf("%s\"%s\":%ld",q?",":"",P[q].name,rfail[q]); printf("}}\n"); return 0; }
