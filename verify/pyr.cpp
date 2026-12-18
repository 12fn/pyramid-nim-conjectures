// Pyramid Nim on the triangular pyramid T_n (Curran, Gray, Locke, Low, Integers 22 (2022) #G2).
//
// Method A: exact Grundy values of EVERY position reachable from T_n.
//
// Coordinates.  A square of T_n is (a,b), a,b >= 0, a+b <= n-1, where a = number of squares
// between it and the left edge of its row and b = number between it and the right edge.
// The top square is (0,0); the bottom row is a+b = n-1.  Square (a,b) sits on (a+1,b) and
// (a,b+1), so the arcs of T_n are (a,b)->(a+1,b) and (a,b)->(a,b+1).
//
// Facts used (each re-checked by the independent brute-force solver brute.py, which plays
// the literal rules of the paper on the digraph, for n <= 9):
//  * A move removes an undominated directed path, so the set R of removed squares stays
//    closed upward (if (a,b) in R then (a-1,b),(a,b-1) in R when they exist): R is a Young
//    diagram lambda with lambda_a <= n-a (inside the staircase).  Positions <-> such lambda.
//  * An undominated directed path in the remaining digraph is a straight run of cells
//    added in one row of lambda ((a,l_a),(a,l_a+1),...) or in one column of lambda
//    (a right-then-down or down-then-right turn would need a cell already removed whose
//    upper neighbour is still present).  So the options of lambda are: raise lambda_a to
//    any w <= min(lambda_{a-1}, n-a) (row move), or lengthen a column by m >= 1 cells
//    (column move), keeping a partition inside the staircase.
//
// Ranking: lambda = (l_0 >= l_1 >= ... >= l_{n-1} >= 0), l_a <= n-a.  rank(lambda) is its
// lexicographic rank = sum_a P[a][l_a], with P[a][w] = sum_{x<w} N[a+1][x], N[a][v] = number
// of valid tails (l_a..l_{n-1}) with l_a <= v.  Every option is componentwise >= and !=, hence
// lex-greater, so processing states in decreasing rank order is a valid DP order.
// Number of states = Catalan(n+1).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
#include <algorithm>
#include <chrono>

typedef unsigned long long u64;
static int n;
static u64 N_[40][40], P_[40][40];
static uint8_t *G;
static int lam[40];
static u64 total, expect_rank;
static int maxg = 0;

static inline int mex_of(const u64 *bits) {
    for (int w = 0; w < 4; w++) if (~bits[w]) return w * 64 + __builtin_ctzll(~bits[w]);
    return 256;
}

static void process(u64 r) {
    if (r != expect_rank) { fprintf(stderr, "rank order mismatch %llu vs %llu\n", r, expect_rank); exit(2); }
    expect_rank--;
    u64 bits[4] = {0, 0, 0, 0};
    for (int a = 0; a < n; a++) {
        int up = (a == 0) ? n : lam[a - 1];
        int cap = std::min(up, n - a);
        if (lam[a] >= cap) continue;              // no addable cell in row a
        // row moves: raise lam[a] to w in (lam[a], cap]
        u64 base = r - P_[a][lam[a]];
        for (int w = lam[a] + 1; w <= cap; w++) {
            int g = G[base + P_[a][w]];
            bits[g >> 6] |= 1ULL << (g & 63);
        }
        // column moves starting at the addable corner (a, b=lam[a]) going down column b
        int b = lam[a];
        u64 rr = r;
        for (int c = a; c < n && c + b <= n - 1 && lam[c] == b; c++) {
            // cell (c,b): its upper neighbour (c-1,b) is removed (c==a: lam[a-1]>b; c>a: added)
            // and its left neighbour (c,b-1) is removed because lam[c]==b.
            rr += P_[c][b + 1] - P_[c][b];
            int g = G[rr];
            bits[g >> 6] |= 1ULL << (g & 63);
        }
    }
    int g = mex_of(bits);
    if (g > 255) { fprintf(stderr, "grundy overflow\n"); exit(3); }
    if (g > maxg) maxg = g;
    G[r] = (uint8_t)g;
}

static void dfs(int a, u64 r) {
    if (a == n) { process(r); return; }
    int up = (a == 0) ? n : lam[a - 1];
    int cap = std::min(up, n - a);
    for (int x = cap; x >= 0; x--) {
        lam[a] = x;
        dfs(a + 1, r + P_[a][x]);
    }
}

static u64 rank_of(const std::vector<int> &l) {
    u64 r = 0;
    for (int a = 0; a < n; a++) {
        int x = a < (int)l.size() ? l[a] : 0;
        int up = (a == 0) ? n : (a - 1 < (int)l.size() ? l[a - 1] : 0);
        if (x < 0 || x > std::min(up, n - a)) { fprintf(stderr, "invalid partition\n"); exit(4); }
        r += P_[a][x];
    }
    return r;
}
static int gr(const std::vector<int> &l) { return G[rank_of(l)]; }

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: pyr n [query]\n"); return 1; }
    n = atoi(argv[1]);
    bool query = argc > 2 && std::string(argv[2]) == "query";
    for (int v = 0; v <= n; v++) N_[n][v] = 1;
    for (int a = n - 1; a >= 0; a--)
        for (int v = 0; v <= n; v++) {
            u64 s = 0;
            for (int x = 0; x <= std::min(v, n - a); x++) s += N_[a + 1][x];
            N_[a][v] = s;
        }
    for (int a = 0; a < n; a++) {
        P_[a][0] = 0;
        for (int w = 1; w <= n + 1; w++) P_[a][w] = P_[a][w - 1] + N_[a + 1][w - 1];
    }
    total = N_[0][n];
    auto t0 = std::chrono::steady_clock::now();
    G = (uint8_t *)malloc(total);
    expect_rank = total - 1;
    dfs(0, 0);
    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (expect_rank != (u64)-1) { fprintf(stderr, "did not visit all states\n"); return 2; }

    if (argc > 3 && std::string(argv[2]) == "dump") {  // write the whole Grundy table, indexed by lex rank
        FILE *f = fopen(argv[3], "wb"); fwrite(G, 1, total, f); fclose(f);
        fprintf(stderr, "dumped %llu bytes\n", total);
        return 0;
    }
    if (query) {  // read partitions (one per line, space-separated parts) from stdin, print Grundy
        char buf[4096];
        while (fgets(buf, sizeof buf, stdin)) {
            std::vector<int> l; char *p = buf; char *e;
            while (true) { long v = strtol(p, &e, 10); if (e == p) break; l.push_back((int)v); p = e; }
            printf("%d\n", gr(l));
        }
        return 0;
    }

    printf("n=%d states=%llu maxGrundy=%d time=%.2fs\n", n, total, maxg, secs);
    // Gr(T_n): lambda empty
    printf("GrT %d %d\n", n, gr({}));
    // T_n^j : top j rows removed = staircase delta_j = (j, j-1, ..., 1)
    for (int j = 0; j <= n; j++) {
        std::vector<int> l; for (int a = 0; a < j; a++) l.push_back(j - a);
        printf("Ttrunc n=%d j=%d rows=%d gr=%d\n", n, j, n - j, gr(l));
    }
    // M_n(k,l): left path of n-k squares from the top removed (row 0 of lambda = n-k), then a path of
    // n-1-l squares down the right side (column 0 of lambda gets length 1 + (n-1-l) = n-l).
    for (int k = 0; k <= n - 1; k++)
        for (int l2 = 0; l2 <= n - 1; l2++) {
            std::vector<int> l; l.push_back(n - k);
            for (int a = 1; a <= n - 1 - l2; a++) l.push_back(1);
            printf("M n=%d k=%d l=%d gr=%d\n", n, k, l2, gr(l));
        }
    // Prop 1 / B_n^k: bottom three rows of T_n full on rows 1,2 (from bottom), arbitrary subset of the
    // n-2 squares of the third row: lambda = delta_{n-3} plus a subset of the cells (a, n-3-a).
    if (n >= 3 && n <= 22) {
        int m = n - 2;
        for (u64 mask = 0; mask < (1ULL << m); mask++) {
            std::vector<int> l(n, 0);
            for (int a = 0; a < n; a++) l[a] = std::max(0, n - 3 - a);
            // present squares on the third row correspond to cells NOT in lambda: cell (a, n-3-a) is removed
            // iff bit a of mask is 0.
            int k = 0;
            for (int a = 0; a < m; a++) {
                if (mask >> a & 1) k++; else l[a] += 1;
            }
            printf("B n=%d mask=%llu k=%d gr=%d\n", n, mask, k, gr(l));
        }
    }
    return 0;
}
