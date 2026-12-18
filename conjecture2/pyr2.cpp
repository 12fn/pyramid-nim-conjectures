// Second, separately written solver for Pyramid Nim (different encoding, ranking and move code from pyrtab.h).
// A position is a set of intervals [i,j] of {0..n-1}, closed under taking subintervals.  It is stored as
// E[i] = 1 + (largest right end of an interval starting at i), or E[i] = i if there is none; then E is nondecreasing.
// Arcs: [i,j] -> [i,j-1] and [i,j] -> [i+1,j].  Components (after shifting to start at 0, width w):
// E[i] >= i+2 for i < w-1, E[w-1] = w.  Rank (colexicographic): sum_{i<=w-2} N[i][E[i]-1], where
// N[i][v] = number of nondecreasing (E[0..i]) with E[j] >= j+2 and E[i] <= v.
// usage: pyr2 N [threads]
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <omp.h>
#include <sys/mman.h>
typedef uint64_t U; const int MX=23;
static U Nn[MX+1][MX+2], off[MX+2]; static uint8_t* A;
static void setup(){ for(int i=0;i<=MX;i++) for(int v=0;v<=MX+1;v++){ U s=0; if(v>=i+2) for(int u=i+2;u<=v;u++) s+= (i==0?1:Nn[i-1][u]); Nn[i][v]=s; }
  off[1]=0; for(int w=1;w<=MX;w++) off[w+1]=off[w]+(w==1?1:Nn[w-2][w]); }
static inline U rk(const int8_t*E,int s,int w){ U r=off[w]; for(int i=0;i+1<w;i++) r+=Nn[i][E[s+i]-s-1]; return r; }
static void unrk(U r,int w,int8_t*E){ E[w-1]=w; for(int i=w-2;i>=0;i--){ int v=i+2; while(v<E[i+1] && Nn[i][v]<=r) v++; r-=Nn[i][v-1]; E[i]=v; } }
static int grundy(const int8_t*E,int m);
static int comp_value(const int8_t*E,int s,int w){ U x=rk(E,s,w); int v=__atomic_load_n(&A[x],__ATOMIC_RELAXED); if(v!=255) return v;
  int8_t F[MX+1]; for(int i=0;i<w;i++) F[i]=E[s+i]-s; v=grundy(F,w); __atomic_store_n(&A[x],(uint8_t)v,__ATOMIC_RELAXED); return v; }
static int value(const int8_t*E,int m){ int x=0,s=0; for(int i=0;i<m;i++){ if(E[i]==i) s=i+1; else if(E[i]==i+1){ x^=comp_value(E,s,i-s+1); s=i+1; } } return x; }
// remove the interval [i,E[i]-1] (currently a source) and every legal continuation of the path
static void walk(int8_t*E,int m,int i,bool*hit){ int t=E[i]-1; E[i]=t; hit[value(E,m)]=true;
  if(t>i){ if(i==0 || E[i-1]<=t-1) walk(E,m,i,hit);            // next vertex [i,t-1]; its other parent is [i-1,t-1]
           if(E[i+1]==t+1) walk(E,m,i+1,hit); }                // next vertex [i+1,t]; its other parent is [i+1,t+1]
  E[i]=t+1; }
static int grundy(const int8_t*E0,int m){ int8_t E[MX+1]; memcpy(E,E0,m); bool hit[256]; memset(hit,0,sizeof hit);
  for(int i=0;i<m;i++) if(E[i]>i && (i==0 || E[i-1]<E[i])) walk(E,m,i,hit);
  int g=0; while(hit[g]) g++; return g; }
static void Mpos(int n,int k,int l,int8_t*E){ for(int i=0;i<n;i++) E[i]=n; E[0]=k; for(int i=1;i<n;i++) if(n-i>l) E[i]=n-1; }
int main(int argc,char**argv){ int N=atoi(argv[1]); omp_set_num_threads(argc>2?atoi(argv[2]):6); setup();
  U sz=off[N+1]; A=(uint8_t*)mmap(0,sz,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0); if(A==MAP_FAILED) return 1;
  #pragma omp parallel for
  for(U b=0;b<(sz>>20)+1;b++){ U a=b<<20,e=a+(1<<20)<sz?a+(1<<20):sz; if(a<sz) memset(A+a,255,e-a); }
  for(int w=1;w<=N;w++){ U cntw=off[w+1]-off[w]; double t0=omp_get_wtime(); U fp=0; U hist[64]; memset(hist,0,sizeof hist);
    #pragma omp parallel for schedule(dynamic,8192) reduction(+:fp) reduction(+:hist[:64])
    for(U r=0;r<cntw;r++){ int8_t E[MX+1]; unrk(r,w,E); int v=comp_value(E,0,w);
      U h=1469598103934665603ULL; for(int i=0;i<w;i++){ h^=(U)(E[i]-i); h*=1099511628211ULL; } h^=h>>29; fp+=(U)(v+1)*h; hist[v<64?v:63]++; }
    int n=w; int8_t E[MX+1]; for(int i=0;i<n;i++) E[i]=n; printf("n=%d Gr(T_n)=%d | M(k,k) k=0..n-1:",n,value(E,n));
    for(int k=0;k<n;k++){ Mpos(n,k,k,E); printf(" %d",value(E,n)); }
    printf(" | M(n-1,k) k=0..n-1:"); for(int k=0;k<n;k++){ Mpos(n,n-1,k,E); printf(" %d",value(E,n)); }
    printf(" | width-n components %llu fingerprint %016llx hist:",(unsigned long long)cntw,(unsigned long long)fp); for(int g=0;g<64;g++) if(hist[g]) printf(" %d:%llu",g,(unsigned long long)hist[g]);
    printf(" | %.1fs\n",omp_get_wtime()-t0); fflush(stdout); } }
