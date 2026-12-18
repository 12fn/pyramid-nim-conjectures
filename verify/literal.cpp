// Method C: second, differently structured solver for Pyramid Nim on T_n (n <= 15).
//
// * Works on the digraph of Definition 3 directly: vertex (r,i), r = row from the bottom
//   (0..n-1), i = position in the row (0..n-1-r); arcs (r,i)->(r-1,i) and (r,i)->(r-1,i+1).
// * A position is the bitset of remaining vertices (unsigned __int128, n(n+1)/2 <= 120 bits).
// * Options = remaining set minus V(P) for every directed path P of the remaining digraph whose
//   vertex set is undominated (no arc y->x with x in P, y remaining and not in P), checked on the
//   whole vertex set of P at every prefix.  NO straight-line / Young-diagram reduction is used.
//   Paths are grown vertex by vertex; a prefix that is not undominated is not extended.  This is
//   sound in any DAG: if y->x, x in the prefix and y not in it, y cannot appear later on the path
//   (x precedes y on the path would give a directed cycle x->...->y->x).
// * Top-down memoised recursion in a hash table (no ranking, no ordering assumptions).
//
// Output: same report lines as pyr.cpp, plus optional full-table comparison against a pyr dump.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <chrono>

typedef unsigned __int128 u128;
typedef unsigned long long u64;
static int n, nv;
static int id[20][20];
static int vr[200], vi[200];
static std::vector<int> outs[200], ins[200];
static u128 inmask[200];

struct H { size_t operator()(const u128 &x) const {
    u64 a = (u64)x, b = (u64)(x >> 64);
    a ^= b * 0x9E3779B97F4A7C15ULL; a ^= a >> 31; a *= 0xBF58476D1CE4E5B9ULL; a ^= a >> 29;
    return (size_t)a; } };
static std::unordered_map<u128, uint8_t, H> memo;

static inline bool bit(u128 m, int v) { return (m >> v) & 1; }

// collect all options of 'rem'
static void paths(u128 rem, u128 pm, int last, std::vector<u128> &opts) {
    // pm is an undominated directed path ending at 'last': record it, then try to extend
    opts.push_back(rem & ~pm);
    for (int w : outs[last]) {
        if (!bit(rem, w) || bit(pm, w)) continue;
        u128 np = pm | ((u128)1 << w);
        bool und = true;
        for (int x = 0; x < nv && und; x++)
            if (bit(np, x) && (inmask[x] & rem & ~np)) und = false;
        if (und) paths(rem, np, w, opts);
    }
}

static int grundy(u128 rem) {
    auto it = memo.find(rem);
    if (it != memo.end()) return it->second;
    std::vector<u128> opts;
    for (int v = 0; v < nv; v++) {
        if (!bit(rem, v)) continue;
        u128 pm = (u128)1 << v;
        if (inmask[v] & rem & ~pm) continue;   // single-vertex path {v} not undominated
        paths(rem, pm, v, opts);
    }
    bool seen[256] = {false};
    for (u128 o : opts) { int g = grundy(o); seen[g] = true; }
    int g = 0; while (seen[g]) g++;
    memo.emplace(rem, (uint8_t)g);
    return g;
}

int main(int argc, char **argv) {
    n = atoi(argv[1]);
    if (n > 15) { fprintf(stderr, "n<=15 only\n"); return 1; }
    nv = 0;
    for (int r = 0; r < n; r++) for (int i = 0; i < n - r; i++) { id[r][i] = nv; vr[nv] = r; vi[nv] = i; nv++; }
    for (int r = 1; r < n; r++) for (int i = 0; i < n - r; i++) {
        int u = id[r][i];
        for (int d = 0; d < 2; d++) { int w = id[r - 1][i + d]; outs[u].push_back(w); ins[w].push_back(u); }
    }
    for (int v = 0; v < nv; v++) { inmask[v] = 0; for (int u : ins[v]) inmask[v] |= (u128)1 << u; }
    memo.reserve(n >= 14 ? 40000000 : 1000000);
    u128 full = 0; for (int v = 0; v < nv; v++) full |= (u128)1 << v;
    auto t0 = std::chrono::steady_clock::now();
    int gT = grundy(full);
    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("n=%d states=%zu time=%.2fs\n", n, memo.size(), secs);
    printf("GrT %d %d\n", n, gT);
    // T_n^j: top j rows removed = keep rows r < n-j
    for (int j = 0; j <= n; j++) {
        u128 m = 0; for (int v = 0; v < nv; v++) if (vr[v] < n - j) m |= (u128)1 << v;
        printf("Ttrunc n=%d j=%d rows=%d gr=%d\n", n, j, n - j, grundy(m));
    }
    // M_n(k,l): remove the left-side path of n-k squares from the top: squares (r,0), r >= k;
    // then the right-side path of n-1-l squares just below the top: squares (r, n-1-r), l <= r <= n-2.
    for (int k = 0; k <= n - 1; k++) for (int l = 0; l <= n - 1; l++) {
        u128 m = full;
        for (int r = k; r <= n - 1; r++) m &= ~((u128)1 << id[r][0]);
        for (int r = l; r <= n - 2; r++) m &= ~((u128)1 << id[r][n - 1 - r]);
        printf("M n=%d k=%d l=%d gr=%d\n", n, k, l, grundy(m));
    }
    if (argc > 2) {   // compare every state with the rank-indexed table dumped by pyr
        FILE *f = fopen(argv[2], "rb");
        std::vector<uint8_t> T; { fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET); T.resize(sz); fread(T.data(), 1, sz, f); fclose(f); }
        // own lexicographic ranking of l = (l_0..l_{n-1}), l_a = #removed squares at offset i=a from the left
        static u64 cnt[20][20];   // cnt[a][v] = # valid tails l_a..l_{n-1} with l_a <= v
        for (int v = 0; v <= n; v++) cnt[n][v] = 1;
        for (int a = n - 1; a >= 0; a--) for (int v = 0; v <= n; v++) {
            u64 s = 0; for (int x = 0; x <= std::min(v, n - a); x++) s += cnt[a + 1][x]; cnt[a][v] = s; }
        if ((size_t)cnt[0][n] != T.size() || T.size() != memo.size()) { printf("SIZE MISMATCH %llu %zu %zu\n", cnt[0][n], T.size(), memo.size()); return 2; }
        size_t bad = 0, notyoung = 0;
        for (auto &kv : memo) {
            u128 rem = kv.first; int lam[20] = {0};
            for (int v = 0; v < nv; v++) if (!bit(rem, v)) lam[vi[v]]++;
            // check removed set is exactly the Young diagram {(a,b): b < lam_a}, b = n-1-r-i
            for (int v = 0; v < nv; v++) {
                int a = vi[v], b = n - 1 - vr[v] - vi[v];
                if (bit(rem, v) == (b < lam[a])) { notyoung++; break; }
            }
            u64 rk = 0;
            for (int a = 0; a < n; a++) for (int x = 0; x < lam[a]; x++) rk += cnt[a + 1][x];
            if (rk >= T.size() || T[rk] != kv.second) bad++;
        }
        printf("COMPARE states=%zu mismatches=%zu non-Young=%zu\n", memo.size(), bad, notyoung);
    }
    return 0;
}
