/* Order-sensitive rivals F(x)=u x+a on Z_n added to installed shifts S.
 * Their derived group is the translations by gcd(u-1,n), of order m=n/gcd(u-1,n), so replay needs ceil(log2 m) extra bits.
 * Translations by multiples of m commute with F, so sources 0..m-1 give the worst delay.
 * usage: rivals n m samples seed s1 s2 ...   (samples 0 = every (u,a); m=n: a=0 without loss when gcd(u-1,n)=1)
 * prints best worst delay found, and for m=n also the least eccentricity of source 0 (a lower bound for the family). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int n,k,S[8]; static int*F,*G,*q; static uint16_t*d; static uint64_t rs;
static uint64_t rnd(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static long gcd(long a,long b){while(b){long t=a%b;a=b;b=t;}return a;}
static void setF(long u,long a){long y=a%n;for(int x=0;x<n;x++){F[x]=y;G[y]=x;y+=u;y%=n;}}
static int ecc(int src,int lim){memset(d,255,2*n);int h=0,t=0;q[t++]=src;d[src]=0;
  while(h<t){int x=q[h++];int l=d[x]+1;if(l>lim&&t<n)return 9999; if(t==n)return d[q[t-1]];
    #define V(Y) {int z_=(Y);if(d[z_]==65535){d[z_]=l;q[t++]=z_;}}
    V(F[x])V(G[x])for(int i=0;i<k;i++){int y=x+S[i];if(y>=n)y-=n;V(y)y=x-S[i];if(y<0)y+=n;V(y)}}
  return t==n?d[q[t-1]]:9999;}
static int diam_all(int lim){ /* all sources, 64 at a time, x -> -x symmetry when a=0 */
  uint64_t*A=calloc(n,8),*B=malloc(8L*n);int worst=0;
  for(int b=0;b<=n/2;b+=64){memset(A,0,8L*n);for(int i=0;i<64;i++)A[(b+i)%n]|=1ull<<i;int r=0;
    for(;;){uint64_t all=~0ull;for(int x=0;x<n;x++)all&=A[x];if(all==~0ull)break;if(++r>lim){free(A);free(B);return 9999;}
      for(int x=0;x<n;x++)B[x]=A[x]|A[F[x]]|A[G[x]];
      for(int i=0;i<k;i++){int s=S[i];for(int x=0;x<n-s;x++)B[x]|=A[x+s];for(int x=n-s;x<n;x++)B[x]|=A[x+s-n];for(int x=0;x<s;x++)B[x]|=A[x-s+n];for(int x=s;x<n;x++)B[x]|=A[x-s];}
      uint64_t*t=A;A=B;B=t;}
    if(r>worst)worst=r;}
  free(A);free(B);return worst;}
typedef struct{int e;long u;}P;static int cp(const void*a,const void*b){return ((P*)a)->e-((P*)b)->e;}
int main(int c,char**v){n=atoi(v[1]);long m=atol(v[2]),sm=atol(v[3]);rs=88172645463325252ull^(uint64_t)(atol(v[4])*1000003+n);for(int i=0;i<9;i++)rnd();
  k=c-5;for(int i=0;i<k;i++)S[i]=atoi(v[5+i]);F=malloc(4L*n);G=malloc(4L*n);q=malloc(4L*n+64);d=malloc(2L*n);
  long g=n/m;int best=9998;long bu=0,ba=0,tested=0;
  if(m==n){long cnt=sm?sm:n;P*p=malloc(sizeof(P)*cnt);long np=0;int lo=9999;
    for(long i=0;i<cnt;i++){long u=sm?2+rnd()%(n-3):i;if(u<2||gcd(u,n)>1||gcd(u-1,n)>1)continue;setF(u,0);int e=ecc(0,lo+1);tested++;if(e<lo)lo=e;p[np].e=e;p[np++].u=u;}
    qsort(p,np,sizeof(P),cp);for(int i=0;i<np&&i<12&&p[i].e<best;i++){setF(p[i].u,0);int e=diam_all(best-1);if(e<best){best=e;bu=p[i].u;}}
    printf("{\"n\":%d,\"m\":%ld,\"exhaustive\":%d,\"tested\":%ld,\"least_ecc0\":%d,\"best\":%d,\"u\":%ld,\"a\":0}\n",n,m,!sm,tested,lo,best,bu);return 0;}
  for(long j=1;j<m;j++){long u=1+j*g;if(gcd(u,n)>1||n/gcd(u-1,n)!=m)continue;
    long cnt=sm?sm:n;for(long i=0;i<cnt;i++){long a=sm?rnd()%n:i;setF(u,a);int w=0;for(int s=0;s<m&&w<best;s++){int e=ecc(s,best-1);if(e>w)w=e;}tested++;if(w<best){best=w;bu=u;ba=a;}}}
  printf("{\"n\":%d,\"m\":%ld,\"exhaustive\":%d,\"tested\":%ld,\"best\":%d,\"u\":%ld,\"a\":%ld}\n",n,m,!sm,tested,best,bu,ba);}
