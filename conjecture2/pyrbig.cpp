// usage: pyrbig N [threads] [loadfile] [savefile [saveW]]   -- fills the table for widths 1..N, prints per-n data.
#include "pyrtab.h"
#include <omp.h>
#include <sys/mman.h>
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
    int n=w; sc h[MAXW+2]; u64 hist[256]={0}; int mx=0;
    #pragma omp parallel for reduction(+:hist[:256])
    for(u64 x=base[w];x<base[w+1];x++) hist[tab[x]]++;
    for(int g=0;g<255;g++) if(hist[g]) mx=g;
    Tn(n,n,h); printf("n=%d Gr(T_n)=%d | bottom m rows:",n,total(h,n));
    for(int m=1;m<=n;m++){ Tn(n,m,h); printf(" %d",total(h,n)); }
    printf(" | options M(n-1,k) k=0..n-1:"); for(int k=0;k<n;k++){ Mn(n,n-1,k,h); printf(" %d",total(h,n)); }
    if(n>=3&&n%2){ bool ok=true; printf(" | Conj2 M(k,k) k=0..n-2:"); for(int k=0;k<=n-2;k++){ Mn(n,k,k,h); int g=total(h,n); if(g!=1) ok=false; printf(" %d",g);} Mn(n,n-1,n-1,h); int g=total(h,n); printf(" ; M(n-1,n-1)=%d Conj2 %s",g,(ok&&g==0)?"HOLDS":"FAILS"); }
    printf(" | comps(width n)=%llu maxGr=%d zeros=%llu ones=%llu moves=%llu time=%.1fs\n",tot[w],mx,hist[0],hist[1],moves,omp_get_wtime()-t0); fflush(stdout);
  } }
