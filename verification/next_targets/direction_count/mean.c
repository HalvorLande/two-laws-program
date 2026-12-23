/* Greedy history when the gain is the fall in AVERAGE delay (sum over all targets, exact integers).
 * mode 0: every shift scored exactly, every tie kept (up to cap 40).
 * mode 1: shifts pre-ranked on 16 random windows of 128 targets, the best 400 scored exactly (heuristic: an upper bound).
 * usage: mean n kmax mode seed  -> n, paths of summed distances */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define KM 7
#define BL 1024
typedef uint16_t u16; typedef struct{int s[KM]; long long D[KM+1];} St;
static int n,jmax; /* jmax<=32000 and distances<=32000: 16-bit sums cannot wrap */ static u16*d; static int*q; static uint64_t rs;
static uint64_t rnd(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static long inv(long a,long m){long t=0,nt=1,r=m,nr=a%m;while(nr){long Q=r/nr,x=t-Q*nt;t=nt;nt=x;x=r-Q*nr;r=nr;nr=x;}return r==1?(t%m+m)%m:0;}
static int cmpi(const void*a,const void*b){return *(int*)a-*(int*)b;}
static int lt(const int*a,const int*b,int k){for(int i=0;i<k;i++)if(a[i]!=b[i])return a[i]<b[i];return 0;}
static void canon(int*s,int k){int b[KM],h=0,t[KM];for(int i=0;i<k;i++){long u=inv(s[i],n);if(!u)continue;for(int j=0;j<k;j++){long v=u*s[j]%n;t[j]=v>n-v?n-v:v;}qsort(t,k,sizeof(int),cmpi);if(!h||lt(t,b,k)){memcpy(b,t,sizeof b);h=1;}}memcpy(s,b,k*sizeof(int));}
static void bfs(const int*s,int k){
  if(k==1){for(int i=0;i<n;i++){int v=i<n-i?i:n-i;d[i]=v>32000?32000:v;}}
  else{for(int i=0;i<n;i++)d[i]=65535;int h=0,t=0;q[t++]=0;d[0]=0;while(h<t){int x=q[h++],l=d[x]+1;for(int i=0;i<k;i++){int y=(x+s[i])%n;if(d[y]==65535){d[y]=l;q[t++]=y;}y=(x-s[i]+n)%n;if(d[y]==65535){d[y]=l;q[t++]=y;}}}}
  for(int i=0;i<BL;i++)d[n+i]=d[i%n];}
static long long part(int e,int x0,int m){u16 c[BL];memcpy(c,d+x0,m*2);int a=x0,b=x0;
  for(int j=1;;j++){u16 mx=0;for(int i=0;i<m;i++)mx=c[i]>mx?c[i]:mx;if(j>=mx||j>jmax)break;a+=e;if(a>=n)a-=n;b-=e;if(b<0)b+=n;const u16*p=d+a,*r=d+b;
    for(int i=0;i<m;i++){u16 v=(p[i]<r[i]?p[i]:r[i])+j;c[i]=v<c[i]?v:c[i];}}
  long long s=0;for(int i=0;i<m;i++)s+=c[i];return s;}
static long long total(int e){long long s=0;int h=(n-1)/2;for(int x=1;x<=h;x+=BL)s+=part(e,x,h-x+1<BL?h-x+1:BL);s*=2;if(n%2==0)s+=part(e,n/2,1);return s;}
typedef struct{long long v;int e;}P; static int cmpp(const void*a,const void*b){const P*x=a,*y=b;return x->v<y->v?-1:x->v>y->v;}
int main(int c,char**a){n=atoi(a[1]);int kmax=atoi(a[2]),mode=atoi(a[3]);if(!mode&&n>60000)return 2;rs=88172645463325252ull^(uint64_t)(atol(a[4])*1000003+n);for(int i=0;i<9;i++)rnd();
  d=malloc(2*(n+BL));q=malloc(4*n);P*p=malloc(sizeof(P)*(n/2+2));St*L=calloc(1,sizeof(St)),*N;long nl=1;L->s[0]=1;L->D[1]=((long long)n*n)/4;int capd=0;
  for(int k=1;k<kmax;k++){N=malloc(sizeof(St)*(nl*(n/2+1)+1<200000?nl*(n/2+1)+1:200000));long nn=0;
    for(long h=0;h<nl;h++){bfs(L[h].s,k);jmax=32000;if(mode&&k==1){jmax=8;while((long)jmax*jmax<16L*n)jmax++;}int m=0;int w[16];for(int i=0;i<16;i++)w[i]=rnd()%n;
      for(int e=2;e<=n/2;e++){int in=0;for(int i=0;i<k;i++)in|=L[h].s[i]==e;if(in)continue;long long v=0;if(mode)for(int i=0;i<16;i++)v+=part(e,w[i],128);else v=total(e);p[m].v=v;p[m++].e=e;}
      qsort(p,m,sizeof(P),cmpp);if(mode){if(m>400)m=400;for(int i=0;i<m;i++)p[i].v=total(p[i].e);qsort(p,m,sizeof(P),cmpp);}
      for(int i=0;i<m&&p[i].v==p[0].v&&nn<199999;i++){N[nn]=L[h];N[nn].s[k]=p[i].e;N[nn].D[k+1]=p[i].v;canon(N[nn].s,k+1);int dup=0;for(long j=0;j<nn&&!dup;j++)dup=!memcmp(&N[j],&N[nn],sizeof(St));nn+=!dup;if(k+1==kmax)break;}}
    if(nn>40){nn=40;capd=1;} free(L);L=N;nl=nn;}
  printf("{\"n\":%d,\"mode\":%d,\"sampled\":%d,\"paths\":[",n,mode,capd);int f=1;for(long i=0;i<nl;i++){int seen=0;for(long j=0;j<i;j++)seen|=!memcmp(L[i].D,L[j].D,sizeof L->D);if(seen)continue;printf("%s[",f?"":",");f=0;for(int k=1;k<=kmax;k++)printf("%s%lld",k>1?",":"",L[i].D[k]);printf("]");}printf("]}\n");}
