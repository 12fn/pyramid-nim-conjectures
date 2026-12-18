// Pyramid Nim (Curran, Gray, Locke, Low, Integers 22 (2022) #G2): dense Grundy table over connected components.
// Position inside T_n = order ideal of intervals of {0..n-1}, encoded by h[i] = number of intervals [i,i+r-1], r=1..h[i],
// still present in column i; ideal condition h[i+1] >= h[i]-1, h[i] <= n-i.
// The position is a disjoint sum of "components": maximal runs h[a..b] with h[b]=1 and h[j]>=2 for a<=j<b.
// Components of width w are in bijection with sequences g=h-1, g[w-1]=0, g[j]>=1 (j<w-1), g[j+1]>=g[j]-1; there are
// Catalan(w-1) of them and rankc() is their lexicographic rank.  tab[base[w]+rank] = Grundy value (0xFF = unknown).
#include <bits/stdc++.h>
typedef unsigned long long u64; typedef signed char sc;
const int MAXW=22;
static u64 cnt[MAXW+2][MAXW+3], S[MAXW+2][MAXW+3], tot[MAXW+3], base[MAXW+3];
static uint8_t* tab;
static void init_tables(){
  memset(cnt,0,sizeof cnt); memset(S,0,sizeof S);
  cnt[0][0]=1; cnt[1][1]=1;
  for(int d=2;d<=MAXW;d++) for(int v=1;v<=d;v++){ u64 s=0; for(int w=std::max(v-1,1);w<=d-1;w++) s+=cnt[d-1][w]; cnt[d][v]=s; }
  for(int d=0;d<=MAXW;d++){ S[d][0]=0; for(int v=0;v<=MAXW+1;v++) S[d][v+1]=S[d][v]+cnt[d][v]; }
  tot[1]=1; for(int w=2;w<=MAXW+1;w++){ tot[w]=S[w-1][w]; }
  base[1]=0; for(int w=1;w<=MAXW+1;w++) base[w+1]=base[w]+tot[w];
}
static inline u64 rankc(const sc* h,int w){
  u64 r=base[w]; int lo=1;
  for(int j=0;j<w-1;j++){ int d=w-1-j; int g=h[j]-1; r+=S[d][g]-S[d][lo]; lo = g-1>1?g-1:1; }
  return r; }
static void unrankc(u64 r,int w,sc* h){ // r relative to base[w]
  int lo=1;
  for(int j=0;j<w-1;j++){ int d=w-1-j; int g=lo; while(S[d][g+1]-S[d][lo]<=r) g++; r-=S[d][g]-S[d][lo]; h[j]=g+1; lo=g-1>1?g-1:1; }
  h[w-1]=1; }
static bool nextc(sc* h,int w){ // lexicographic successor within width w; false if last
  for(int j=w-2;j>=0;j--){ int d=w-1-j; if(h[j]-1<d){ h[j]++; for(int k=j+1;k<w-1;k++){ int v=h[k-1]-2; h[k]=(v>1?v:1)+1; } h[w-1]=1; return true; } }
  return false; }
static int solve(const sc* p,int w,u64 idx);
static inline int getc(const sc* p,int w){ u64 idx=rankc(p,w); int v=__atomic_load_n(&tab[idx],__ATOMIC_RELAXED); if(v==0xFF) v=solve(p,w,idx); return v; }
static inline int total(const sc* h,int m){ int g=0,s=0; for(int i=0;i<m;i++){ if(h[i]==0) s=i+1; else if(h[i]==1){ g^=getc(h+s,i-s+1); s=i+1; } } return g; }
struct Ctx{ sc H[MAXW+2]; int m; u64 seen[4]; u64 nmoves; };
static void rec(Ctx&c,int r,int i){
  sc old=c.H[i]; c.H[i]=r-1; int g=total(c.H,c.m); c.seen[g>>6]|=1ULL<<(g&63); c.nmoves++;
  if(r>1){ if(!(i>0 && c.H[i-1]>=r)) rec(c,r-1,i); if(i+1<c.m && c.H[i+1]==r-1) rec(c,r-1,i+1); }
  c.H[i]=old; }
static thread_local u64 g_moves=0;
static int mex_of(const sc* p,int w){ // Grundy value of an arbitrary ideal vector, computed from its options
  Ctx c; memcpy(c.H,p,w); c.m=w; c.seen[0]=c.seen[1]=c.seen[2]=c.seen[3]=0; c.nmoves=0;
  for(int i=0;i<w;i++){ int r=c.H[i]; if(r>=1 && !(i>0 && c.H[i-1]>=r+1)) rec(c,r,i); }
  g_moves+=c.nmoves;
  int g=0; while(c.seen[g>>6]>>(g&63)&1) g++; return g; }
static int solve(const sc* p,int w,u64 idx){ int g=mex_of(p,w); __atomic_store_n(&tab[idx],(uint8_t)g,__ATOMIC_RELAXED); return g; }
static void Tn(int n,int rows,sc* h){ for(int i=0;i<n;i++) h[i]=std::min(rows,n-i); }
static void Mn(int n,int k,int l,sc* h){ Tn(n,n,h); h[0]=k; for(int r=n-1;r>l;r--){ int i=n-r; if(h[i]>r-1) h[i]=r-1; } }
