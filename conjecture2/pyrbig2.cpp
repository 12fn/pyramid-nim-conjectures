// usage: pyrbig N [threads] [loadfile] [savefile [saveW]]   -- fills the table for widths 1..N, prints per-n data.
#include "pyrtab.h"
#include <omp.h>
#include <sys/mman.h>
#include "verifyfn.h"
int main(int argc,char**argv){ int N=atoi(argv[1]); int th=argc>2?atoi(argv[2]):6; const char* lf=argc>3?argv[3]:"-"; const char* sf=argc>4?argv[4]:"-"; int saveW=argc>5?atoi(argv[5]):N;
  init_tables(); omp_set_num_threads(th);
  u64 sz=base[N+1]; tab=(uint8_t*)mmap(0,sz,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0); if(tab==MAP_FAILED){perror("mmap");return 1;}
  #pragma omp parallel for schedule(static)
  for(u64 b=0;b<(sz+(1<<24)-1)>>24;b++){ u64 a=b<<24, e=std::min(sz,a+(1<<24)); memset(tab+a,0xFF,e-a); }
  int doneW=0;
  if(strcmp(lf,"-")){ FILE*f=fopen(lf,"rb"); if(f){ fseek(f,0,SEEK_END); u64 L=ftell(f); fseek(f,0,SEEK_SET); while(doneW<N && base[doneW+2]<=L) doneW++; if(fread(tab,1,base[doneW+1],f)!=base[doneW+1]){perror("read");return 1;} fclose(f); fprintf(stderr,"loaded widths <=%d\n",doneW);} }
  for(int w=1;w<=N;w++){ double t0=omp_get_wtime(); u64 moves=0;
    if(w>doneW){ const u64 CH=1<<14; u64 nch=(tot[w]+CH-1)/CH;
      #pragma omp parallel for schedule(dynamic,1) reduction(+:moves)
      for(u64 c=0;c<nch;c++){ sc h[MAXW+2]; u64 a=c*CH,e=std::min(tot[w],a+CH); unrankc(a,w,h); g_moves=0;
        for(u64 x=a;x<e;x++){ if(x>a) nextc(h,w); if(__atomic_load_n(&tab[base[w]+x],__ATOMIC_RELAXED)==0xFF) solve(h,w,base[w]+x); }
        moves+=g_moves; }
      if(strcmp(sf,"-") && (w==saveW)){ std::string tmp=std::string(sf)+".tmp"; FILE*f=fopen(tmp.c_str(),"wb"); if(fwrite(tab,1,base[w+1],f)!=base[w+1]) perror("write"); fclose(f); rename(tmp.c_str(),sf); }
    }
    if(w>=20){ u64 bad=0; const u64 SAMP=20000000ULL; u64 Nw=tot[w];
      #pragma omp parallel for schedule(dynamic,4096) reduction(+:bad)
      for(u64 t=0;t<SAMP;t++){ u64 x=(u64)((t*0x9E3779B97F4A7C15ULL+0x1234567ULL)%Nw); sc hh[24]; unrankc(x,w,hh); if(rankc(hh,w)!=base[w]+x || mexgen(hh,w)!=tab[base[w]+x]) bad++; }
      printf("width %d: independent-generator check of %llu sampled components: mismatches %llu\n",w,SAMP,bad); fflush(stdout); }
    int n=w; sc h[MAXW+2]; u64 hist[256]={0}; int mx=0;
    u64 fp=0; { const u64 CH=1<<14; u64 nch=(tot[w]+CH-1)/CH;
    #pragma omp parallel for schedule(dynamic,1) reduction(+:hist[:256]) reduction(+:fp)
    for(u64 c=0;c<nch;c++){ sc hh[MAXW+2]; u64 a=c*CH,e=std::min(tot[w],a+CH); unrankc(a,w,hh);
      for(u64 x=a;x<e;x++){ if(x>a) nextc(hh,w); int v=tab[base[w]+x]; hist[v]++; u64 q=1469598103934665603ULL; for(int i=0;i<w;i++){ q^=(u64)hh[i]; q*=1099511628211ULL; } q^=q>>29; fp+=(u64)(v+1)*q; } } }
    for(int g=0;g<255;g++) if(hist[g]) mx=g;
    Tn(n,n,h); printf("n=%d Gr(T_n)=%d | bottom m rows:",n,total(h,n));
    for(int m=1;m<=n;m++){ Tn(n,m,h); printf(" %d",total(h,n)); }
    printf(" | options M(n-1,k) k=0..n-1:"); for(int k=0;k<n;k++){ Mn(n,n-1,k,h); printf(" %d",total(h,n)); }
    if(n>=3&&n%2){ bool ok=true; printf(" | Conj2 M(k,k) k=0..n-2:"); for(int k=0;k<=n-2;k++){ Mn(n,k,k,h); int g=total(h,n); if(g!=1) ok=false; printf(" %d",g);} Mn(n,n-1,n-1,h); int g=total(h,n); printf(" ; M(n-1,n-1)=%d Conj2 %s",g,(ok&&g==0)?"HOLDS":"FAILS"); }
    if(n>=5&&n%2){ int minX=999,nW0=0; for(int k=0;k<=n-3;k++){ for(int a2=std::max(k,1)-1;a2<=n-3;a2++){ h[0]=k; h[1]=a2; for(int i=2;i<n;i++) h[i]=(n-i>k?n-i-1:n-i); int g=total(h,n); if(a2==n-3){ if(g==0) nW0++; } else if(g<minX) minX=g; } }
      h[0]=n-3; h[1]=n-4; for(int i=2;i<n;i++) h[i]=std::min(n-2,n-i); int gy=total(h,n); h[0]=n-2; h[1]=n-3; int gw=total(h,n);
      printf(" | reduction: min Gr X(k,a)=%d, #k<=n-3 with W(k)=0: %d of %d, Gr(Y)=%d, Gr(W(n-2))=%d",minX,nW0,n-2,gy,gw); }
    printf(" | matrix M(k,l) rows k=0..n-1:"); for(int k=0;k<n;k++){ printf(" ["); for(int l=0;l<n;l++){ Mn(n,k,l,h); printf("%s%d",l?",":"",total(h,n)); } printf("]"); }
    printf(" | fingerprint %016llx hist:",fp); for(int g=0;g<255;g++) if(hist[g]) printf(" %d:%llu",g,hist[g]);
    printf(" | comps(width n)=%llu maxGr=%d zeros=%llu ones=%llu moves=%llu time=%.1fs\n",tot[w],mx,hist[0],hist[1],moves,omp_get_wtime()-t0); fflush(stdout);
  } }
