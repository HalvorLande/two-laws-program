/* Exact greedy history of commuting shift calls on a ring of n stations.
 *
 * State: a set S of shifts containing 1 (mod n, up to sign and unit multiples).
 * Step : over EVERY shift e in 2..n/2 not in S, find the least diameter of S+e; keep every tie.
 * Covering test: diam(S+e) <= T  iff  every x has a j, |j|<=T, with dist_S(x-j e) <= T-|j|.
 * One uncovered x rejects e. A shift is accepted only after all x have been covered.
 * If more than `cap` tied classes reach a level, a seeded random sample of them is followed (sampled=1).
 *
 * usage: greedy n kmax cap seed     -> one JSON line
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define KM 7
#define BL 2048
typedef uint16_t u16;
typedef struct { int s[KM]; int D[KM+1]; } St;     /* D[k] = diameter with k calls */
static int n;
static uint64_t rs;
static uint64_t rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static long egcd_inv(long a,long m){ long t=0,nt=1,r=m,nr=a%m; while(nr){long q=r/nr,x; x=t-q*nt;t=nt;nt=x; x=r-q*nr;r=nr;nr=x;} return r==1?(t%m+m)%m:0; }
static double vol(int k,int r){ double s=0; for(int j=0;j<=k&&j<=r;j++){ double a=1,b=1; for(int i=0;i<j;i++){a=a*(k-i)/(i+1); b=b*(r-i)/(i+1);} s+=a*b*(double)(1<<j);} return s; }
static int rho(int k){ int r=0; while(vol(k,r)<n-0.5) r++; return r; }
static int cmpi(const void*a,const void*b){ return *(int*)a-*(int*)b; }
static int kcmp; static int cmps(const void*a,const void*b){ const St*x=a,*y=b; int c=memcmp(x->s,y->s,sizeof(int)*kcmp); return c?c:memcmp(x->D,y->D,sizeof x->D); }
static void canon(int*s,int k){
  int best[KM],have=0,t[KM];
  for(int i=0;i<k;i++){ long u=egcd_inv(s[i],n); if(!u) continue;
    for(int j=0;j<k;j++){ long v=(u*s[j])%n; if(v>n-v) v=n-v; t[j]=(int)v; }
    qsort(t,k,sizeof(int),cmpi);
    if(!have||memcmp(t,best,k*sizeof(int))<0){ int less=!have; if(have) for(int j=0;j<k;j++) if(t[j]!=best[j]){ less=t[j]<best[j]; break; }
      if(less){ memcpy(best,t,k*sizeof(int)); have=1; } }
    else { for(int j=0;j<k;j++) if(t[j]!=best[j]){ if(t[j]<best[j]) memcpy(best,t,k*sizeof(int)); break; } }
  }
  memcpy(s,best,k*sizeof(int));
}
static u16 *d; static int *q;                      /* d holds n+BL entries, wrapped */
static int bfs(const int*s,int k){
  if(k==1){ for(int i=0;i<n;i++){ int v=i<n-i?i:n-i; d[i]=v>65000?65000:v; } for(int i=0;i<BL;i++) d[n+i]=d[i%n]; return n/2; } /* ring; clamp avoids 16-bit overflow */
  for(int i=0;i<n;i++) d[i]=65535; int h=0,t=0; q[t++]=0; d[0]=0; int last=0;
  while(h<t){ int x=q[h++]; last=d[x]; for(int i=0;i<k;i++){ int y=x+s[i]; if(y>=n)y-=n; if(d[y]==65535){d[y]=last+1;q[t++]=y;} y=x-s[i]; if(y<0)y+=n; if(d[y]==65535){d[y]=last+1;q[t++]=y;} } }
  for(int i=0;i<BL;i++) d[n+i]=d[i%n];
  return last;
}
static inline int covered(int x,int e,int T){
  if(d[x]<=T) return 1; int a=x,b=x;
  for(int j=1;j<=T;j++){ a+=e; if(a>=n)a-=n; b-=e; if(b<0)b+=n; if(d[a]<=T-j||d[b]<=T-j) return 1; }
  return 0;
}
static int full(int e,int T,int*bad){
  static uint8_t c[BL];
  int half=n/2+1;
  for(int x0=0;x0<half;x0+=BL){ int m=half-x0<BL?half-x0:BL; memset(c,0,sizeof c);
    int a=x0,b=x0;
    for(int j=0;j<=T;j++){ u16 th=T-j; const u16*p=d+a,*r=d+b; for(int i=0;i<m;i++) c[i]|=(uint8_t)((p[i]<=th)|(r[i]<=th));
      a+=e; if(a>=n)a-=n; b-=e; if(b<0)b+=n; }
    for(int i=0;i<m;i++) if(!c[i]){ *bad=x0+i; return 0; } }
  return 1;
}
#define NW 24
#define NR 40
static int W[NW],R[NR];
static int ok(int e,int T){
  for(int i=0;i<NW;i++) if(!covered(W[i],e,T)){ if(i){int j=i/2,w=W[i];W[i]=W[j];W[j]=w;} return 0; }
  for(int i=0;i<NR;i++) if(!covered(R[i],e,T)){ int j=NW-1-(int)(rnd()%8); W[j]=R[i]; return 0; }
  int bad; if(!full(e,T,&bad)){ W[NW-1-(int)(rnd()%8)]=bad; return 0; }
  return 1;
}
int main(int argc,char**argv){
  n=atoi(argv[1]); int kmax=atoi(argv[2]); long cap=atol(argv[3]); rs=0x9E3779B97F4A7C15ull^((uint64_t)atol(argv[4])*1000003ull+(uint64_t)n*7919ull);
  for(int i=0;i<10;i++) rnd();
  d=malloc((n+BL)*sizeof(u16)); q=malloc(n*sizeof(int)); int*win=malloc((n/2+2)*sizeof(int));
  St*L=malloc(sizeof(St)); long nl=1; memset(L,0,sizeof(St)); L[0].s[0]=1; L[0].D[1]=n/2;
  int sampled[KM+1]={0}; long classes[KM+1]={0}; classes[1]=1;
  for(int k=1;k<kmax;k++){
    if(nl>cap){ for(long i=0;i<cap;i++){ long j=i+(long)(rnd()%(nl-i)); St t=L[i];L[i]=L[j];L[j]=t; } nl=cap; sampled[k]=1; }
    long ncap=1024,nn=0; St*N=malloc(ncap*sizeof(St)); int lo=rho(k+1),hint=lo+2+lo/10;
    for(long h=0;h<nl;h++){ St st=L[h]; bfs(st.s,k);
      for(int i=0;i<NW;i++)W[i]=rnd()%n; for(int i=0;i<NR;i++)R[i]=rnd()%n;
      /* One pass. T is the best diameter so far; a shift that passes T is then tried at T-1, T-2, ... */
      int T=hint<st.D[k]?hint:st.D[k],nw=0;
      for(;;){ nw=0;
        for(int e=2;e<=n/2;e++){ int in=0; for(int i=0;i<k;i++) in|=st.s[i]==e; if(in||!ok(e,T)) continue;
          while(T>lo&&ok(e,T-1)){ T--; nw=0; }
          win[nw++]=e; if(k+1==kmax&&T==lo) break; }
        if(nw||T>=st.D[k]) break; T+=1; }
      if(nw&&T<hint) hint=T;
      if(!nw){ continue; }                          /* no shift improves or ties: only at tiny n */
      if(k+1==kmax) nw=1;                           /* leaves: only the diameter matters */
      for(int i=0;i<nw;i++){ if(nn==ncap){ncap*=2;N=realloc(N,ncap*sizeof(St));} N[nn]=st; N[nn].s[k]=win[i]; N[nn].D[k+1]=T; if(k+1<kmax) canon(N[nn].s,k+1); nn++; }
    }
    kcmp=k+1; if(k+1<kmax){ qsort(N,nn,sizeof(St),cmps); long m=0; for(long i=0;i<nn;i++) if(!m||cmps(&N[m-1],&N[i])) N[m++]=N[i]; nn=m; }
    free(L); L=N; nl=nn; classes[k+1]=nn; if(!nn){ printf("{\"n\":%d,\"end\":%d}\n",n,k); return 0; }
  }
  /* distinct diameter paths */
  printf("{\"n\":%d,\"classes\":[",n); for(int k=1;k<kmax;k++) printf("%s%ld",k>1?",":"",classes[k]);
  int any=0; for(int k=1;k<=KM;k++) any|=sampled[k]; printf("],\"sampled\":%d,\"paths\":[",any);
  int first=1; for(long i=0;i<nl;i++){ int seen=0; for(long j=0;j<i&&!seen;j++) seen=!memcmp(L[i].D,L[j].D,sizeof L[i].D); if(seen) continue;
    long c=0; for(long j=i;j<nl;j++) c+=!memcmp(L[i].D,L[j].D,sizeof L[i].D);
    printf("%s[[",first?"":","); first=0; for(int k=1;k<=kmax;k++) printf("%s%d",k>1?",":"",L[i].D[k]); printf("],%ld,[",c); for(int k=0;k<kmax;k++) printf("%s%d",k?",":"",L[i].s[k]); printf("]]"); }
  printf("]}\n"); return 0;
}
