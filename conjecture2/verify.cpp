// Second method: consistency check of a table file with an independently written move generator.
// For a component (unranked from its index) build the explicit vertex set, enumerate moves straight from the definition
// (remove a directed path P, >=1 vertex, such that no remaining vertex outside P has an arc into P), split the result into
// connected components by flood fill on the underlying undirected graph, look their values up in the table, take the mex and
// compare with the stored value.  If every entry passes, the table IS the Grundy function (induction on number of vertices).
// usage: verify tabfile W [threads] [sample_per_width (0 = all)]
#include "pyrtab.h"
#include <omp.h>
#include "verifyfn.h"
int main(int argc,char**argv){ init_tables(); FILE*f=fopen(argv[1],"rb"); fseek(f,0,SEEK_END); u64 L=ftell(f); fseek(f,0,SEEK_SET); tab=(uint8_t*)malloc(L); if(fread(tab,1,L,f)!=L) return 1; fclose(f);
  int W=atoi(argv[2]); int th=argc>3?atoi(argv[3]):6; u64 samp=argc>4?strtoull(argv[4],0,10):0; omp_set_num_threads(th);
  if(base[W+1]>L){ fprintf(stderr,"table too short\n"); return 1; }
  for(int w=1;w<=W;w++){ u64 bad=0,chk=0; u64 N=tot[w]; bool all=(samp==0||samp>=N); u64 cnt=all?N:samp;
    #pragma omp parallel for schedule(dynamic,4096) reduction(+:bad,chk)
    for(u64 t=0;t<cnt;t++){ u64 x=all?t:(u64)((t*0x9E3779B97F4A7C15ULL+0x1234567ULL)%N); sc h[24]; unrankc(x,w,h);
      if(rankc(h,w)!=base[w]+x){ bad++; continue; } chk++; if(mexgen(h,w)!=tab[base[w]+x]) bad++; }
    printf("width %d: checked %llu of %llu components (%s), mismatches %llu\n",w,chk,N,all?"all":"sample",bad); fflush(stdout); } }
