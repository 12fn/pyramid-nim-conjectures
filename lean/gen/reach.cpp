// For a root position, list options with Grundy value and reachable-set size.
#include "game.h"
#include <string>
#include <cstring>
static std::vector<char> vis;
static long reachsize(const Lam &l) {
    std::fill(vis.begin(), vis.end(), 0);
    std::vector<Lam> st{l}, o; long c = 0; vis[rank_of(l)] = 1;
    while (!st.empty()) { Lam x = st.back(); st.pop_back(); c++; options(x, o);
        for (auto &y : o) { u64 r = rank_of(y); if (!vis[r]) { vis[r] = 1; st.push_back(y); } } }
    return c;
}
static void pr(const Lam &l) { printf("("); for (int a = 0; a < n; a++) printf("%d%s", l[a], a + 1 < n ? "," : ""); printf(")"); }
int main(int argc, char **argv) {
    u64 tot = solve(14); vis.resize(tot);
    Lam root(14, 0);
    for (int i = 1; i < argc; i++) root[i - 1] = atoi(argv[i]);
    printf("root "); pr(root); printf(" gr=%d reach=%ld\n", gr(root), reachsize(root));
    std::vector<Lam> o; options(root, o);
    for (auto &x : o) { printf("  opt "); pr(x); printf(" gr=%d reach=%ld\n", gr(x), reachsize(x)); }
}
