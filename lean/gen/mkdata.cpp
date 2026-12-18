// UNTRUSTED generator: writes the Grundy table of all Catalan(n+1) positions reachable from T_n as
// one bitmap per Grundy value, data/B<v>.bin (little-endian, bit r = position of lex rank r), plus
// the rank table P[a][w] as Lean source (PyrNim/Ptab.lean is written from data/ptab.txt by hand-check).
#include "game.h"
#include <string>
#include <sys/stat.h>
int main(int argc, char **argv) {
    int nn = argc > 1 ? atoi(argv[1]) : 14;
    std::string out = argc > 2 ? argv[2] : "../data";
    mkdir(out.c_str(), 0755);
    u64 tot = solve(nn);
    int maxg = 0; for (u64 r = 0; r < tot; r++) maxg = std::max(maxg, (int)G[r]);
    size_t nb = (tot + 7) / 8;
    for (int v = 0; v <= maxg; v++) {
        std::vector<unsigned char> buf(nb, 0);
        for (u64 r = 0; r < tot; r++) if (G[r] == v) buf[r >> 3] |= 1u << (r & 7);
        char fn[512]; snprintf(fn, sizeof fn, "%s/B%02d.bin", out.c_str(), v);
        FILE *f = fopen(fn, "wb"); fwrite(buf.data(), 1, nb, f); fclose(f);
    }
    char fn[512]; snprintf(fn, sizeof fn, "%s/ptab.txt", out.c_str());
    FILE *f = fopen(fn, "w");
    fprintf(f, "n=%d total=%llu maxg=%d\n", nn, tot, maxg);
    for (int a = 0; a < nn; a++) {
        for (int w = 0; w <= nn - a + 1; w++) fprintf(f, "%llu%s", P_[a][w], w <= nn - a ? "," : "\n");
    }
    fclose(f);
    printf("n=%d total=%llu maxg=%d\n", nn, tot, maxg);
}
