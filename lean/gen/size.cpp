// Estimate certificate sizes for proving Gr(root) = g.
#include "game.h"
#include <unordered_map>
#include <map>
#include <queue>
#include <string>
std::unordered_map<u64, int> E, M;      // rank -> value (exact / upper bound)
std::map<u64, Lam> pending;              // rank -> lambda, processed in increasing rank
bool schemeA;
long lookups = 0, optgens = 0;
void needE(const Lam &l) { u64 r = rank_of(l); if (E.count(r)) return; E[r] = gr(l); pending[r] = l; }
void needM(const Lam &l) { u64 r = rank_of(l); if (E.count(r) || M.count(r)) return;
    if (schemeA) { needE(l); return; } M[r] = gr(l); pending[r] = l; }
int main(int argc, char **argv) {
    solve(14);
    schemeA = argc > 1 && std::string(argv[1]) == "A";
    int heur = argc > 2 ? atoi(argv[2]) : 0;
    std::vector<Lam> roots;
    Lam t(14, 0); roots.push_back(t);
    Lam m(14, 0); m[0] = 1; m[1] = m[2] = m[3] = 1; roots.push_back(m);
    int which = argc > 3 ? atoi(argv[3]) : 1;
    needE(roots[which]);
    printf("root gr %d\n", gr(roots[which]));
    std::vector<Lam> opts, opts2;
    while (!pending.empty()) {
        auto it = pending.begin(); u64 r = it->first; Lam l = it->second; pending.erase(it);
        bool exact = E.count(r); int g = gr(l);
        options(l, opts); optgens++;
        std::vector<Lam> os = opts;
        if (exact) for (int w = 0; w < g; w++) {
            const Lam *best = nullptr; bool have = false;
            for (auto &o : os) if (gr(o) == w) { u64 ro = rank_of(o); if (E.count(ro)) { have = true; break; }
                if (!best || (heur == 1 ? rank_of(o) > rank_of(*best) : false)) best = &o; }
            if (!have) needE(*best);
        }
        for (auto &o : os) {
            int go = gr(o); lookups++;
            if (go < g) needM(o);
            else { // go > g: need option of o with E value g
                u64 ro = rank_of(o); if (E.count(ro)) continue;
                options(o, opts2); bool have = false; const Lam *best = nullptr;
                std::vector<Lam> o2 = opts2;
                for (auto &p : o2) if (gr(p) == g) { lookups++; if (E.count(rank_of(p))) { have = true; break; }
                    if (!best || (heur == 1 ? rank_of(p) > rank_of(*best) : false)) best = &p; }
                if (!have) needE(*best);
            }
        }
    }
    printf("scheme %s heur %d: E=%zu M=%zu total=%zu lookups=%ld\n", schemeA ? "A" : "B", heur, E.size(), M.size(), E.size() + M.size(), lookups);
}
