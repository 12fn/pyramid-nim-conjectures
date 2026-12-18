// Symmetric-family test for odd n.  cs(s)=1 iff a central square (interval symmetric about the middle) is a source.
// W = set of mirror-symmetric positions s of T_n for which "Gr(s)=cs(s)" has a proof that uses ONLY symmetric positions
// as the second player's resting points: every first-player move from s + *cs(s) has a reply to s2 + *cs(s2), s2 in W.
// Self-contained (no table).  usage: symw n [verbose]
#include <bits/stdc++.h>
using namespace std;
typedef signed char sc; int n; typedef array<sc,24> V;
V mirror(const V&h){ V g; g.fill(0); for(int i=0;i<n;i++) for(int r=1;r<=h[i];r++){ int j=n-r-i; if(g[j]<r) g[j]=r; } return g; }
bool issym(const V&h){ return mirror(h)==h; }
int cs(const V&h){ for(int i=0;i<n;i++){ int r=h[i]; if(r>=1 && 2*i+r==n && !(i>0&&h[i-1]>=r+1)) return 1; } return 0; }
void recm(V&H,int r,int i,vector<V>&out){ sc old=H[i]; H[i]=r-1; out.push_back(H);
  if(r>1){ if(!(i>0&&H[i-1]>=r)) recm(H,r-1,i,out); if(i+1<n&&H[i+1]==r-1) recm(H,r-1,i+1,out); } H[i]=old; }
void moves(const V&h,vector<V>&out){ V H=h; out.clear(); for(int i=0;i<n;i++){ int r=H[i]; if(r>=1&&!(i>0&&H[i-1]>=r+1)) recm(H,r,i,out); } }
struct VH{ size_t operator()(const V&v)const{ return std::hash<string_view>()(string_view((const char*)v.data(),24)); } };
unordered_map<V,char,VH> memo; long nstates=0;
bool inW(const V&s){ auto it=memo.find(s); if(it!=memo.end()) return it->second; int c=cs(s); bool ok=true; vector<V> ms,rs; moves(s,ms);
  if(c==1){ // opponent removes the token: need a move to s2 in W with cs=0
    bool f=false; for(auto&u:ms) if(issym(u)&&cs(u)==0&&inW(u)){f=true;break;} if(!f) ok=false; }
  for(size_t a=0;ok&&a<ms.size();a++){ const V&u=ms[a]; bool f=false;
    if(c==1 && issym(u) && cs(u)==0 && inW(u)) f=true;       // reply: take the token
    if(!f){ moves(u,rs); for(auto&s2:rs) if(issym(s2)&&cs(s2)==c&&inW(s2)){f=true;break;} }
    if(!f) ok=false; }
  memo[s]=ok; return ok; }
V Tn(){ V h; h.fill(0); for(int i=0;i<n;i++) h[i]=n-i; return h; }
V Mn(int k,int l){ V h=Tn(); h[0]=k; for(int r=n-1;r>l;r--){ int i=n-r; if(h[i]>r-1) h[i]=r-1; } return h; }
int main(int argc,char**argv){ n=atoi(argv[1]);
  printf("n=%d: M(k,k) in W, k=0..n-1:",n); for(int k=0;k<n;k++){ V s=Mn(k,k); printf(" %d",(int)inW(s)); } 
  long w=0; for(auto&p:memo) w+=p.second; printf(" | symmetric positions visited=%zu in W=%ld\n",memo.size(),w);
  if(argc>2){ int shown=0; for(auto&p:memo) if(!p.second && shown++<atoi(argv[2])){ printf("  notW cs=%d h=",cs(p.first)); for(int i=0;i<n;i++) printf("%d ",p.first[i]); puts(""); } } }
