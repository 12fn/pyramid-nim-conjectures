#!/usr/bin/env python3
"""Method B: literal Pyramid Nim on an arbitrary DAG, straight from the rules of
Curran-Gray-Locke-Low, "Pyramid Nim", Integers 22 (2022) #G2, Section 2:

  "A subdigraph H of D is undominated if there are no pairs of vertices x and y with x in V(H)
   and y in V(D) - V(H) such that yx is an arc of D.  Two players play Pyramid Nim on D by
   alternately removing the vertices of an undominated directed path P, where P has at least one
   vertex.  A player loses when there is no move remaining."

No structural shortcut is used: a position is the set of remaining vertices (bitmask); its options
are ALL directed paths v1->v2->...->vm (m >= 1, arcs of the remaining digraph, distinct vertices)
whose vertex set is undominated in the remaining digraph, checked literally.  Grundy = mex.

T_n is built from Definition 3 independently of pyr.cpp: rows r = 0 (bottom, n squares) .. n-1
(top, 1 square); square (r,i), 0 <= i <= n-1-r, sits partially on top of squares (r-1,i) and
(r-1,i+1) of the row below, giving arcs (r,i)->(r-1,i), (r,i)->(r-1,i+1).
"""
import sys
from functools import lru_cache

sys.setrecursionlimit(100000)


class Dag:
    def __init__(self, nv, arcs):
        self.nv = nv
        self.out = [[] for _ in range(nv)]
        self.inn = [[] for _ in range(nv)]
        for (u, v) in arcs:
            self.out[u].append(v)
            self.inn[v].append(u)
        self.memo = {}

    def undominated(self, rem, pset):
        for x in pset:
            for y in self.inn[x]:
                if (rem >> y) & 1 and y not in pset:
                    return False
        return True

    def options(self, rem):
        """All positions reachable in one move: rem minus V(P), P an undominated directed path."""
        res = set()
        # enumerate every directed path in the remaining digraph (no pruning), test each literally
        stack = [(v, (v,)) for v in range(self.nv) if (rem >> v) & 1]
        while stack:
            last, path = stack.pop()
            ps = set(path)
            if self.undominated(rem, ps):
                m = rem
                for v in path:
                    m &= ~(1 << v)
                res.add(m)
            for w in self.out[last]:
                if (rem >> w) & 1 and w not in ps:
                    stack.append((w, path + (w,)))
        return res

    def grundy(self, rem):
        memo = self.memo
        if rem in memo:
            return memo[rem]
        # iterative post-order to avoid deep recursion
        todo = [rem]
        while todo:
            s = todo[-1]
            if s in memo:
                todo.pop()
                continue
            opts = self.options(s)
            missing = [o for o in opts if o not in memo]
            if missing:
                todo.extend(missing)
                continue
            vals = {memo[o] for o in opts}
            g = 0
            while g in vals:
                g += 1
            memo[s] = g
            todo.pop()
        return memo[rem]


def pyramid(n):
    idx = {}
    for r in range(n):
        for i in range(n - r):
            idx[(r, i)] = len(idx)
    arcs = []
    for (r, i), u in idx.items():
        if r >= 1:
            arcs.append((u, idx[(r - 1, i)]))
            arcs.append((u, idx[(r - 1, i + 1)]))
    return Dag(len(idx), arcs), idx


def binary_tree(k):
    # Remark 1: V(B_k) = {1..2^{k+1}-1}, arcs (j,2j),(j,2j+1) for 1 <= j <= 2^k - 1
    nv = 2 ** (k + 1) - 1
    arcs = []
    for j in range(1, 2 ** k):
        arcs.append((j - 1, 2 * j - 1))
        arcs.append((j - 1, 2 * j))
    return Dag(nv, arcs)


def spider(legs):
    # single source 0 with disjoint out-paths of a_j + 1 vertices counting the source
    arcs, nv = [], 1
    for a in legs:
        prev = 0
        for _ in range(a):
            arcs.append((prev, nv))
            prev = nv
            nv += 1
    return Dag(nv, arcs)


def full(d):
    return (1 << d.nv) - 1
