// Independent move generator + flood-fill component split (used by verify.cpp and pyrbig2.cpp). See verify.cpp header.
struct G{ int w; bool p[24][24]; // p[r][i], r=1..w, i=0..w-r : interval [i,i+r-1]
  bool has(int r,int i)const{ return r>=1&&i>=0&&i+r<=w&&p[r][i]; } };
static int value_of(const G&g){ // xor over flood-fill components
  bool seen[24][24]; memset(seen,0,sizeof seen); int val=0;
  for(int r=1;r<=g.w;r++) for(int i=0;i+r<=g.w;i++) if(g.p[r][i]&&!seen[r][i]){
    int stack[600][2],sp=0; int lo=99,hi=-1; int hmax[24]; memset(hmax,0,sizeof hmax); int cntc=0;
    stack[sp][0]=r; stack[sp][1]=i; sp++; seen[r][i]=1;
    while(sp){ sp--; int a=stack[sp][0],b=stack[sp][1]; cntc++; if(b<lo)lo=b; if(b>hi)hi=b; if(a>hmax[b])hmax[b]=a;
      int nb[4][2]={{a-1,b},{a-1,b+1},{a+1,b},{a+1,b-1}};
      for(auto&q:nb) if(g.has(q[0],q[1])&&!seen[q[0]][q[1]]){ seen[q[0]][q[1]]=1; stack[sp][0]=q[0]; stack[sp][1]=q[1]; sp++; } }
    sc h[24]; int tot2=0; for(int c=lo;c<=hi;c++){ h[c-lo]=hmax[c]; tot2+=hmax[c]; }
    if(tot2!=cntc){ fprintf(stderr,"component is not a column-ideal\n"); exit(2); }
    int ww=hi-lo+1; if(h[ww-1]!=1){ fprintf(stderr,"component shape assumption broken\n"); exit(2); } for(int c=0;c<ww-1;c++) if(h[c]<2||h[c+1]<h[c]-1){ fprintf(stderr,"component shape assumption broken\n"); exit(2); }
    int v=tab[rankc(h,ww)]; if(v==0xFF){ fprintf(stderr,"unknown entry\n"); exit(2);} val^=v; }
  return val; }
static void ext(G&g,int r,int i,u64*seen){ // (r,i) already removed, last vertex of the path
  int v=value_of(g); seen[v>>6]|=1ULL<<(v&63);
  int ch[2][2]={{r-1,i},{r-1,i+1}};
  for(auto&c:ch){ if(!g.has(c[0],c[1])) continue; // parents of (r',j): (r'+1,j-1),(r'+1,j)
    if(g.has(c[0]+1,c[1]-1)||g.has(c[0]+1,c[1])) continue; g.p[c[0]][c[1]]=0; ext(g,c[0],c[1],seen); g.p[c[0]][c[1]]=1; } }
static int mexgen(const sc*h,int w){ G g; g.w=w; memset(g.p,0,sizeof g.p); for(int i=0;i<w;i++) for(int r=1;r<=h[i];r++) g.p[r][i]=1;
  u64 seen[4]={0,0,0,0};
  for(int r=1;r<=w;r++) for(int i=0;i+r<=w;i++) if(g.p[r][i] && !g.has(r+1,i-1) && !g.has(r+1,i)){ g.p[r][i]=0; ext(g,r,i,seen); g.p[r][i]=1; }
  int m=0; while(seen[m>>6]>>(m&63)&1) m++; return m; }
