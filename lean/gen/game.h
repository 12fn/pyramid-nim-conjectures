// Shared code: Grundy table of all positions reachable from T_n (n <= 16), positions as Young
// diagrams lambda (lambda_a = removed squares at offset a from the left, see verify/pyr.cpp).
// UNTRUSTED: everything produced from this is re-checked by the Lean kernel.
#pragma once
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
typedef unsigned long long u64;
static int n;
static u64 N_[40][40], P_[40][40];
static uint8_t *G;
static int lam_[40];
static u64 expect_rank;
typedef std::vector<int> Lam;

static inline int mex_of(const u64 *bits) {
    for (int w = 0; w < 4; w++) if (~bits[w]) return w * 64 + __builtin_ctzll(~bits[w]);
    return 256;
}
static u64 rank_of(const Lam &l) {
    u64 r = 0;
    for (int a = 0; a < n; a++) r += P_[a][l[a]];
    return r;
}
// options of lambda, as lambdas (row moves and column moves, as in pyr.cpp)
static void options(const Lam &l, std::vector<Lam> &out) {
    out.clear();
    for (int a = 0; a < n; a++) {
        int up = (a == 0) ? n : l[a - 1];
        int cap = std::min(up, n - a);
        if (l[a] >= cap) continue;
        for (int w = l[a] + 1; w <= cap; w++) { Lam m = l; m[a] = w; out.push_back(m); }
        int b = l[a];
        Lam m = l;
        for (int c = a; c < n && c + b <= n - 1 && l[c] == b; c++) { m[c] = b + 1; out.push_back(m); }
    }
}
static void process(u64 r) {
    expect_rank--;
    u64 bits[4] = {0, 0, 0, 0};
    for (int a = 0; a < n; a++) {
        int up = (a == 0) ? n : lam_[a - 1];
        int cap = std::min(up, n - a);
        if (lam_[a] >= cap) continue;
        u64 base = r - P_[a][lam_[a]];
        for (int w = lam_[a] + 1; w <= cap; w++) { int g = G[base + P_[a][w]]; bits[g >> 6] |= 1ULL << (g & 63); }
        int b = lam_[a]; u64 rr = r;
        for (int c = a; c < n && c + b <= n - 1 && lam_[c] == b; c++) {
            rr += P_[c][b + 1] - P_[c][b];
            int g = G[rr]; bits[g >> 6] |= 1ULL << (g & 63);
        }
    }
    G[r] = (uint8_t)mex_of(bits);
}
static void dfs(int a, u64 r) {
    if (a == n) { process(r); return; }
    int up = (a == 0) ? n : lam_[a - 1];
    int cap = std::min(up, n - a);
    for (int x = cap; x >= 0; x--) { lam_[a] = x; dfs(a + 1, r + P_[a][x]); }
}
static u64 solve(int nn) {
    n = nn;
    for (int v = 0; v <= n; v++) N_[n][v] = 1;
    for (int a = n - 1; a >= 0; a--)
        for (int v = 0; v <= n; v++) { u64 s = 0; for (int x = 0; x <= std::min(v, n - a); x++) s += N_[a + 1][x]; N_[a][v] = s; }
    for (int a = 0; a < n; a++) { P_[a][0] = 0; for (int w = 1; w <= n + 1; w++) P_[a][w] = P_[a][w - 1] + N_[a + 1][w - 1]; }
    u64 total = N_[0][n];
    G = (uint8_t *)malloc(total);
    expect_rank = total - 1;
    dfs(0, 0);
    return total;
}
static int gr(const Lam &l) { return G[rank_of(l)]; }
