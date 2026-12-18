// Greedy construction of a closed family Z of P-positions containing a root: for every s in Z and every option o of s,
// some option of o lies in Z.  Positions are multisets of components, each component up to mirror image, equal pairs cancelled.
// usage: fam tabfile n kind [heur] [print]   kind: U (T_n minus top), R<m> (bottom m rows; must have value 0)
#include "pyrtab.h"
using namespace std;
typedef string C; typedef vector<C> P;   // component = string of heights
C mir(const C&h){ int w=h.size(); C g(w,0); for(int i=0;i<w;i++) for(int r=1;r<=h[i];r++){ int j=w-r-i; if(g[j]<r) g[j]=r; } return g; }
C canon(const C&h){ C m=mir(h); return m<h?m:h; }
void split(const sc*h,int m,P&out){ int s=0; for(int i=0;i<m;i++){ if(h[i]==0) s=i+1; else if(h[i]==1){ out.push_back(canon(C((const char*)h+s,i-s+1))); s=i+1; } } }
P norm(P p){ sort(p.begin(),p.end()); P q; for(size_t i=0;i<p.size();){ if(i+1<p.size()&&p[i]==p[i+1]) i+=2; else q.push_back(p[i++]); } return q; }
int val(const P&p){ int g=0; for(auto&c:p) g^=getc((const sc*)c.data(),c.size()); return g; }
void recm(sc*H,int m,int r,int i,vector<P>&out,const P&rest){ sc old=H[i]; H[i]=r-1; { P q=rest; split(H,m,q); out.push_back(norm(q)); }
  if(r>1){ if(!(i>0&&H[i-1]>=r)) recm(H,m,r-1,i,out,rest); if(i+1<m&&H[i+1]==r-1) recm(H,m,r-1,i+1,out,rest); } H[i]=old; }
void options(const P&p,vector<P>&out){ out.clear(); for(size_t a=0;a<p.size();a++){ if(a>0&&p[a]==p[a-1]) continue; P rest; for(size_t b=0;b<p.size();b++) if(b!=a) rest.push_back(p[b]);
    sc H[32]; int m=p[a].size(); memcpy(H,p[a].data(),m); for(int i=0;i<m;i++){ int r=H[i]; if(!(i>0&&H[i-1]>=r+1)) recm(H,m,r,i,out,rest); } }
  sort(out.begin(),out.end()); out.erase(unique(out.begin(),out.end()),out.end()); }
int cells(const P&p){ int s=0; for(auto&c:p) for(char x:c) s+=x; return s; }
set<P> Z; int heur=0;
string show(const P&p){ string s; for(auto&c:p){ s+="["; for(char x:c){ s+=to_string((int)x); s+=","; } s.back()=']'; } if(p.empty()) s="0"; return s; }
long score(const P&p){ switch(heur){ case 0: return cells(p); case 1: return -cells(p); case 2: return p.size()*1000+cells(p); default: return -(long)p.size()*1000-cells(p);} }
void build(const P&root){ vector<P> st{root}; Z.insert(root);
  while(!st.empty()){ P s=st.back(); st.pop_back(); vector<P> os,rs; options(s,os);
    for(auto&o:os){ options(o,rs); bool f=false; for(auto&r:rs) if(Z.count(r)){f=true;break;} if(f) continue;
      const P*best=0; for(auto&r:rs) if(val(r)==0 && (!best||score(r)<score(*best))) best=&r;
      if(!best){ fprintf(stderr,"no reply?! %s\n",show(o).c_str()); exit(1);} Z.insert(*best); st.push_back(*best); } } }
int main(int argc,char**argv){ init_tables(); FILE*f=fopen(argv[1],"rb"); fseek(f,0,SEEK_END); u64 L=ftell(f); fseek(f,0,SEEK_SET); tab=(uint8_t*)malloc(L); if(fread(tab,1,L,f)!=L) return 1; fclose(f);
  int n=atoi(argv[2]); string kind=argv[3]; heur=argc>4?atoi(argv[4]):0; sc h[32]; P root;
  if(kind[0]=='U'){ Tn(n,n,h); h[0]=n-1; } else Tn(n,atoi(kind.c_str()+1),h);
  split(h,n,root); root=norm(root); if(val(root)!=0){ printf("root value %d != 0\n",val(root)); return 0; }
  build(root); printf("n=%d %s heur=%d |Z|=%zu\n",n,kind.c_str(),heur,Z.size());
  if(argc>5) for(auto&p:Z) printf("  %s\n",show(p).c_str()); }
