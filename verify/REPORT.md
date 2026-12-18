# Pyramid Nim: independent computation of the conjectures of Curran–Gray–Locke–Low

Paper: Stephen J. Curran, Daniel Gray, Stephen C. Locke, Richard M. Low, "Pyramid Nim",
INTEGERS 22 (2022), #G2 (received 8/4/21, published 2/7/22). PDF from
`https://math.colgate.edu/~integers/wg2/wg2.pdf` (not redistributed here).
The programs in this directory were written from the paper only.

Note: the sections below record the computation for n <= 20 as first carried out. The Lean check of the
n = 14 values (`../lean/`) and the n = 21 result for Conjecture 2 came later; see "Independent re-runs"
at the end of this file and the top-level README for the current status. In particular, the statement
"Nothing here is kernel-checked in Lean" below refers to this directory only.

## Headline

**Conjecture 3 is false. Conjecture 1 is false. Both first fail at n = 14.**
The value the paper derives from them in Theorem 6, Gr(T_n) = n for even n, also fails:
**Gr(T_14) = 13** (not 14), **Gr(T_18) = 10** (not 18), **Gr(T_20) = 9** (not 20). Gr(T_16) = 16 does hold.
Conjecture 2 holds for every odd n from 3 to 19 (the odd-n half of Theorem 6, Gr(T_n) = 1, holds
for every odd n up to 19 as well). Computed range: every n from 1 to 20 (n = 20 by method A only).

Smallest counterexamples:
* Conjecture 3: n = 14, k = 10. **Gr(M_14(13,10)) = 15**; the conjecture says k+1 = 11.
  Other failures at n = 14: k = 11 (11, conj. 10), k = 12 (12, conj. 13), k = 13 (10, conj. 12).
  All even n <= 12 satisfy it for every k.
* Conjecture 1: n = 14, 12 rows (T_14^2, first statement with k = 6): **Gr(T_14^2) = 10**, conjectured 12.
  Also T_14^1 (13 rows): 10, conjectured 12; and T_14^0 = T_14: 13, conjectured 14.
  All n <= 13 satisfy it for every k.
* Theorem 6 is a conditional statement ("suppose Conjectures 2 and 3 are true"), so it is not
  refuted. Its conclusion is false for n = 14, 18 and 20, which by itself proves that Conjecture 3
  fails (Case 2 of its proof uses only Conjecture 3). This part does not depend on how
  M_n(k,l) is read, because T_n is unambiguous.

Status (what is checked and how):
* Computer-checked outside Lean, by two independently written exact solvers that agree on every
  one of the 9,694,845 positions reachable from T_14 (and on all positions for every n <= 15).
  A third code path (Python, the literal rule with no pruning) confirms the local mex at the
  failing positions and their options. Nothing here is kernel-checked in Lean. Nothing is argued
  only on paper, except the reduction proof sketched under "Method A" (which is itself
  machine-confirmed for n <= 15).
* Confidence that the counterexamples are real: very high. The only realistic risk would be a
  misreading of the rules, and the rules as implemented reproduce every value the paper states
  or proves (Theorems 1–5, Proposition 1 for every third-row subset, Example 2, Lemmas 3–4,
  Conjecture 3 for every even n <= 12, Conjecture 2 for every odd n <= 19).

## Rules, as quoted from the paper (Section 2)

> Let D be a directed acyclic graph. [...] A subdigraph H of D is undominated if there are no pairs
> of vertices x and y with x in V(H) and y in V(D) − V(H) such that yx is an arc of D. Two players
> play Pyramid Nim on D by alternately removing the vertices of an undominated directed path P,
> where P has at least one vertex. A player loses when there is no move remaining.

> Definition 3. The triangular pyramid of height n, denoted by T_n, is the directed acyclic graph,
> with n squares in the bottom row, that has vertices representing the squares in a 2-dimensional
> pyramid with a directed edge from square A to square B if square A sits partially on top of square B.

> Definition 6. Let T_n^j denote the triangular pyramid of height n with the top j rows removed.

> Definition 9. Let n ⩾ 3 be an integer and 0 ⩽ k, ℓ ⩽ n−1 be integers. The digraph M_n(k, ℓ) is
> the digraph T_n with an undominated path on n − k vertices removed from the left side of T_n
> followed by the removal of an undominated path on n − 1 − ℓ vertices on the right side. The result
> is a digraph with an undominated path on k vertices on the left side of M_n(k, ℓ) and an
> undominated path on ℓ vertices on the right side.

> Conjecture 1. Let n be a positive integer. If k is an integer such that 0 ⩽ 2k ⩽ n, then
> Gr(T_n^{n−2k}) = 0 if n is odd, and Gr(T_n^{n−2k}) = 2k if n is even.
> If k is an integer such that 0 ⩽ 2k + 1 ⩽ n, then
> Gr(T_n^{n−2k−1}) = 1 if n is odd, and Gr(T_n^{n−2k−1}) = 2k if n is even.

> Conjecture 2. Let n ⩾ 3 be an odd integer and 0 ⩽ k ⩽ n − 2 be an integer. Then,
> Gr(M_n(k, k)) = 1. Also, Gr(M_n(n − 1, n − 1)) = 0.

> Conjecture 3. Let n ⩾ 2 be an even integer and 0 ⩽ k ⩽ n − 1 be an integer. Then,
> Gr(M_n(n − 1, k)) = k − 1 if k is odd, and Gr(M_n(n − 1, k)) = k + 1 if k is even.

> Theorem 6. Suppose n is a positive integer, and suppose Conjectures 2 and 3 are true. Then
> Gr(T_n) = 1 if n is odd, and Gr(T_n) = n if n is even.

Reading of Definition 9 used: the "left side" is the left edge of the pyramid starting at the top
square, the "right side" the right edge; M_n(k,ℓ) = T_n minus the top n−k squares of the left edge
and minus the n−1−ℓ squares of the right edge directly below the top. This is the reading under
which, as in the proof of Theorem 6, the options of T_n are exactly M_n(n−1,k), 0 ⩽ k ⩽ n−1, up to
reflection (confirmed by the solvers: T_14 has 27 raw options = 1 + 13 + 13) and M_n(n−1,k) has
M_n(k,k) as an option. Under this reading Conjectures 2 and 3 hold for every n ⩽ 13.

## Method

Coordinates: square (a,b) with a squares to its left and b to its right in its row (top = (0,0),
bottom row a+b = n−1); (a,b) sits on (a+1,b) and (a,b+1).

**Method A (`pyr.cpp`, bottom-up over all positions).**
1. Removed sets stay closed upward (a move only removes vertices whose remaining in-neighbours
   are removed with them), so every reachable position is T_n minus a Young diagram λ inside the
   staircase (λ_a ⩽ n−a). There are Catalan(n+1) of them.
2. An undominated directed path is straight: after a step down-left the next square's other
   upper neighbour would have to be already removed, which forces a square that is still present
   to be removed (contradiction); same for down-right. So the moves are: lengthen one row of λ by
   any amount, or lengthen one column of λ by any amount, keeping a partition inside the staircase.
3. λ is ranked lexicographically; rank = Σ_a P[a][λ_a] separates over rows, so each option's rank
   is an O(1) update. Every option is lexicographically larger, so a single pass in decreasing
   rank order computes all Grundy values (one byte each). n = 19 has 6,564,120,420 positions
   (6.6 GB, 407 s single core); n = 20 has 24,466,267,020 (24.5 GB, 1484 s).
Facts 1–2 are not assumed by methods B and C, and are confirmed by them (every reachable removed
set is a Young diagram; reachable-position counts equal Catalan(n+1); all values agree).

**Method B (`brute.py`, literal).** Any DAG; position = bitmask of remaining vertices; options =
every directed path of the remaining digraph (all of them enumerated, no pruning) whose vertex
set is undominated, tested literally. T_n is built from Definition 3 in (row, position) coordinates.
Used for n ⩽ 10 on all positions and for the paper's other games (paths, spiders, B_k).

**Method C (`literal.cpp`, differently structured second solver).** Literal digraph of
Definition 3 in (row, position) coordinates; position = 128-bit vertex set; options = all
undominated directed paths, grown vertex by vertex with the undominated condition rechecked on the
whole path set (a prefix that fails is not extended, sound in any DAG: a dominating vertex outside
the prefix can never join the path later without a directed cycle); top-down memoised recursion
in a hash table; no ranking, no Young-diagram or straight-path assumption. It then re-derives each
state's λ with its own ranking code and compares against method A's dumped table.

**Certificate (`cert/G14.bin.gz`, `checkcert.py`).** Full Grundy table for n = 14, 9,694,845 bytes
indexed by the lexicographic rank of λ (λ_a = number of removed squares at offset a from the left);
sha256 of the uncompressed table b9d6f09eb2ce978bce0e60457f76223213e5c769cf29b807417d1974242bd694.
The table is correct iff every entry is the mex of its options' entries. `literal.cpp 14
cert/G14.bin` (after gunzip) checks it in full (COMPARE: 0 mismatches). `checkcert.py` re-checks
the local mex condition with the unpruned Python rule at T_14, T_14^1, T_14^2, all 196 M_14(k,ℓ),
every option of those, and 3000 random positions: 8,176 checks, 0 failures.

Witness detail at n = 14 (from `out/checkcert14.log`):
* T_14: option values {0..12, 15}, mex 13. The options are M_14(13,k), k = 0..13, with values
  1, 0, 3, 2, 5, 4, 7, 6, 9, 8, **15**, 11, **12**, **10** (conjecture: ..., 11, 10, 13, 12).
  The value 13 is missing, so Gr(T_14) = 13.
* M_14(13,10): option values {0..14}, mex 15.
* T_14^2: option values {0..9, 11, 15}, mex 10. T_14^1: option values {0..9, 11, 12, 15}, mex 10.

## Validation against the paper (all pass)

From `validate.log` (method B, n ⩽ 10) and method A (n ⩽ 20):
* Observation 1 (disjoint paths = Nim): 7 cases. Theorem 1 (single source, other outdegrees ⩽ 1):
  24 spiders, Gr = mex(S). Theorem 2: Gr(B_k) = 1, 2, 1, 4 for k = 0..3. Example 1 (XOR) is implicit.
* Example 2: T_3 has exactly 3 moves up to isomorphism (5 raw).
* Lemmas 3–4: 1 ⩽ Gr(T_n) ⩽ n for all n ⩽ 20.
* Theorem 3 (T_n^{n−1}), Theorem 4 (T_n^{n−2}), Theorem 5 (T_n^{n−3}): all n ⩽ 20 (method A) and n ⩽ 10 (method B).
* Proposition 1, Gr(B_n^k) = σ(n,k), for EVERY subset of the third row (2^{n−2} digraphs): all n ⩽ 20 (A), n ⩽ 10 (B).
* Method A = method B on all positions for n ⩽ 10; method A = method C on all positions for n ⩽ 15
  (35,357,670 positions at n = 15), with identical report lines (all T_n^j and all M_n(k,ℓ)).
* The comparison was mutation-tested (one flipped byte in the table is detected).

## Files
* The paper itself is not redistributed; see the URL above.
* `pyr.cpp` (method A), `literal.cpp` (method C), `brute.py` (method B), `validate.py`, `analyze.py`, `checkcert.py`.
* `out/n<N>.txt` – method A output per n: Gr(T_n), every T_n^j, every M_n(k,ℓ) (0 ⩽ k,ℓ ⩽ n−1),
  every B_n^k subset. `out/lit<N>.txt` – method C output and COMPARE line (n = 5, 8, 10–15).
* `out/analysis.md` – the tables below; `validate.log`; `out/checkcert14.log`; `cert/G14.bin.gz`.

Reproduce: `g++ -O2 -march=native -o pyr pyr.cpp && g++ -O2 -o literal literal.cpp`;
`for n in $(seq 1 20); do ./pyr $n > out/n$n.txt; done; python3 analyze.py`;
`python3 validate.py 10`; `./pyr 14 dump cert/G14.bin && ./literal 14 cert/G14.bin`; `python3 checkcert.py 3000`.

# Full value tables (method A, n ⩽ 20; n ⩽ 15 also method C on every position; n ⩽ 10 also method B)

## Paper theorems (method A)

| n | Gr(T_n) | Thm6 pred | Thm3 T_n^{n-1} | Thm4 T_n^{n-2} | Thm5 T_n^{n-3} | Prop1 (all subsets) |
|---|---|---|---|---|---|---|
| 1 | 1 | 1 ok | 1 | - | - | - |
| 2 | 2 | 2 ok | 0 | 2 | - | - |
| 3 | 1 | 1 ok | 1 | 0 | 1 | ok (2 subsets) |
| 4 | 4 | 4 ok | 0 | 2 | 2 | ok (4 subsets) |
| 5 | 1 | 1 ok | 1 | 0 | 1 | ok (8 subsets) |
| 6 | 6 | 6 ok | 0 | 2 | 2 | ok (16 subsets) |
| 7 | 1 | 1 ok | 1 | 0 | 1 | ok (32 subsets) |
| 8 | 8 | 8 ok | 0 | 2 | 2 | ok (64 subsets) |
| 9 | 1 | 1 ok | 1 | 0 | 1 | ok (128 subsets) |
| 10 | 10 | 10 ok | 0 | 2 | 2 | ok (256 subsets) |
| 11 | 1 | 1 ok | 1 | 0 | 1 | ok (512 subsets) |
| 12 | 12 | 12 ok | 0 | 2 | 2 | ok (1024 subsets) |
| 13 | 1 | 1 ok | 1 | 0 | 1 | ok (2048 subsets) |
| 14 | 13 | 14 FAILS | 0 | 2 | 2 | ok (4096 subsets) |
| 15 | 1 | 1 ok | 1 | 0 | 1 | ok (8192 subsets) |
| 16 | 16 | 16 ok | 0 | 2 | 2 | ok (16384 subsets) |
| 17 | 1 | 1 ok | 1 | 0 | 1 | ok (32768 subsets) |
| 18 | 10 | 18 FAILS | 0 | 2 | 2 | ok (65536 subsets) |
| 19 | 1 | 1 ok | 1 | 0 | 1 | ok (131072 subsets) |
| 20 | 9 | 20 FAILS | 0 | 2 | 2 | ok (262144 subsets) |

## Conjecture 1: Gr(T_n^{n-m}) for the truncated pyramid with m rows (m = n - j)

Conjectured: m = 2k even -> 0 (n odd) / 2k (n even); m = 2k+1 odd -> 1 (n odd) / 2k (n even).

| n | m=0 | m=1 | m=2 | m=3 | m=4 | m=5 | m=6 | m=7 | m=8 | m=9 | m=10 | m=11 | m=12 | m=13 | m=14 | m=15 | m=16 | m=17 | m=18 | m=19 | m=20 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 0 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 2 | 0 | 0 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 3 | 0 | 1 | 0 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 4 | 0 | 0 | 2 | 2 | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 5 | 0 | 1 | 0 | 1 | 0 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 6 | 0 | 0 | 2 | 2 | 4 | 4 | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 7 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 8 | 0 | 0 | 2 | 2 | 4 | 4 | 6 | 6 | 8 |  |  |  |  |  |  |  |  |  |  |  |  |
| 9 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 |  |  |  |  |  |  |  |  |  |  |  |
| 10 | 0 | 0 | 2 | 2 | 4 | 4 | 6 | 6 | 8 | 8 | 10 |  |  |  |  |  |  |  |  |  |  |
| 11 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 |  |  |  |  |  |  |  |  |  |
| 12 | 0 | 0 | 2 | 2 | 4 | 4 | 6 | 6 | 8 | 8 | 10 | 10 | 12 |  |  |  |  |  |  |  |  |
| 13 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 |  |  |  |  |  |  |  |
| 14 | 0 | 0 | 2 | 2 | 4 | 4 | 6 | 6 | 8 | 8 | 10 | 10 | **10** (conj 12) | **10** (conj 12) | **13** (conj 14) |  |  |  |  |  |  |
| 15 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 |  |  |  |  |  |
| 16 | 0 | 0 | 2 | 2 | 4 | 4 | 6 | 6 | 8 | 8 | 10 | 10 | **11** (conj 12) | **13** (conj 12) | **13** (conj 14) | **15** (conj 14) | 16 |  |  |  |  |
| 17 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 |  |  |  |
| 18 | 0 | 0 | 2 | 2 | 4 | 4 | 6 | 6 | 8 | 8 | 10 | 10 | 12 | **10** (conj 12) | **13** (conj 14) | **9** (conj 14) | **10** (conj 16) | **9** (conj 16) | **10** (conj 18) |  |  |
| 19 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 1 |  |
| 20 | 0 | 0 | 2 | 2 | 4 | 4 | 6 | 6 | 8 | 8 | **8** (conj 10) | **11** (conj 10) | **9** (conj 12) | **8** (conj 12) | **11** (conj 14) | **8** (conj 14) | **9** (conj 16) | **14** (conj 16) | **10** (conj 18) | **8** (conj 18) | **9** (conj 20) |

## Conjecture 2 (n odd >= 3): Gr(M_n(k,k)) = 1 for 0<=k<=n-2, Gr(M_n(n-1,n-1)) = 0

| n | k=0 | k=1 | k=2 | k=3 | k=4 | k=5 | k=6 | k=7 | k=8 | k=9 | k=10 | k=11 | k=12 | k=13 | k=14 | k=15 | k=16 | k=17 | k=18 | k=19 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 3 | 1 | 1 | 0 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 5 | 1 | 1 | 1 | 1 | 0 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 7 | 1 | 1 | 1 | 1 | 1 | 1 | 0 |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 9 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 0 |  |  |  |  |  |  |  |  |  |  |  |
| 11 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 0 |  |  |  |  |  |  |  |  |  |
| 13 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 0 |  |  |  |  |  |  |  |
| 15 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 0 |  |  |  |  |  |
| 17 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 0 |  |  |  |
| 19 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 0 |  |

## Conjecture 3 (n even >= 2): Gr(M_n(n-1,k)) = k-1 (k odd), k+1 (k even), 0<=k<=n-1

| n | k=0 | k=1 | k=2 | k=3 | k=4 | k=5 | k=6 | k=7 | k=8 | k=9 | k=10 | k=11 | k=12 | k=13 | k=14 | k=15 | k=16 | k=17 | k=18 | k=19 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 2 | 1 | 0 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 4 | 1 | 0 | 3 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 6 | 1 | 0 | 3 | 2 | 5 | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 8 | 1 | 0 | 3 | 2 | 5 | 4 | 7 | 6 |  |  |  |  |  |  |  |  |  |  |  |  |
| 10 | 1 | 0 | 3 | 2 | 5 | 4 | 7 | 6 | 9 | 8 |  |  |  |  |  |  |  |  |  |  |
| 12 | 1 | 0 | 3 | 2 | 5 | 4 | 7 | 6 | 9 | 8 | 11 | 10 |  |  |  |  |  |  |  |  |
| 14 | 1 | 0 | 3 | 2 | 5 | 4 | 7 | 6 | 9 | 8 | **15** (conj 11) | **11** (conj 10) | **12** (conj 13) | **10** (conj 12) |  |  |  |  |  |  |
| 16 | 1 | 0 | 3 | 2 | 5 | 4 | 7 | 6 | 9 | **10** (conj 8) | **8** (conj 11) | **12** (conj 10) | 13 | **11** (conj 12) | **14** (conj 15) | **15** (conj 14) |  |  |  |  |
| 18 | 1 | 0 | 3 | 2 | 5 | 4 | 7 | 6 | **11** (conj 9) | 8 | **13** (conj 11) | **15** (conj 10) | **12** (conj 13) | **21** (conj 12) | **14** (conj 15) | **16** (conj 14) | 17 | **9** (conj 16) |  |  |
| 20 | 1 | 0 | 3 | 2 | 5 | 4 | 7 | 6 | **14** (conj 9) | **21** (conj 8) | **12** (conj 11) | **23** (conj 10) | **11** (conj 13) | **24** (conj 12) | 15 | **17** (conj 14) | **16** (conj 17) | **18** (conj 16) | **20** (conj 19) | **8** (conj 18) |

## Summary

n range: 1..20
Paper theorem checks failing: none
Conjecture 1 failures (n, m rows, got, conjectured): [(14, 12, 10, 12), (14, 13, 10, 12), (14, 14, 13, 14), (16, 12, 11, 12), (16, 13, 13, 12), (16, 14, 13, 14), (16, 15, 15, 14), (18, 13, 10, 12), (18, 14, 13, 14), (18, 15, 9, 14), (18, 16, 10, 16), (18, 17, 9, 16), (18, 18, 10, 18), (20, 10, 8, 10), (20, 11, 11, 10), (20, 12, 9, 12), (20, 13, 8, 12), (20, 14, 11, 14), (20, 15, 8, 14), (20, 16, 9, 16), (20, 17, 14, 16), (20, 18, 10, 18), (20, 19, 8, 18), (20, 20, 9, 20)]
Conjecture 2 failures (n, k, got, conjectured): none
Conjecture 3 failures (n, k, got, conjectured): [(14, 10, 15, 11), (14, 11, 11, 10), (14, 12, 12, 13), (14, 13, 10, 12), (16, 9, 10, 8), (16, 10, 8, 11), (16, 11, 12, 10), (16, 13, 11, 12), (16, 14, 14, 15), (16, 15, 15, 14), (18, 8, 11, 9), (18, 10, 13, 11), (18, 11, 15, 10), (18, 12, 12, 13), (18, 13, 21, 12), (18, 14, 14, 15), (18, 15, 16, 14), (18, 17, 9, 16), (20, 8, 14, 9), (20, 9, 21, 8), (20, 10, 12, 11), (20, 11, 23, 10), (20, 12, 11, 13), (20, 13, 24, 12), (20, 15, 17, 14), (20, 16, 16, 17), (20, 17, 18, 16), (20, 18, 20, 19), (20, 19, 8, 18)]

## Independent re-runs (2026-12-18)

- `python3 checkcert.py` re-run: T_14 Gr = 13 (options miss 13), M_14(13,10) Gr = 15, 8176 local mex
  checks, 0 failures (4 min).
- **Lean:** `../lean/` kernel-checks Gr(T_14) = 13, Gr(M_14(13,10)) = 15 (so not Conjecture 3),
  Gr(T_14^2) = 10 (so not Conjecture 1), and the failure of Theorem 6's conclusion at n = 14. A clean
  rebuild from source succeeded; see `../lean/STATUS.md`.
- **Conjecture 2 is false at n = 21.** The component solvers in `../conjecture2/` (programs D and E of
  the paper) give Gr(M_21(k,k)) = 4, 5, 0, 4 for k = 8, 9, 12, 13. As an independent check, this
  directory's `pyr.cpp` (method A) was compiled fresh and run with `./pyr 21`: 91,482,563,640 states,
  4,940 s, peak 89 GB, exit 0. Output: `out/pyr21_methodA.out.gz`.
  - Gr(M_21(k,k)), k = 0..20: `1 1 1 1 1 1 1 1 4 5 1 1 0 4 1 1 1 1 1 1 0`. This is identical to
    `../conjecture2/run21.out` and fails at k = 8, 9, 12, 13.
  - The M_21(20,k) row is also identical, and Gr(T_21) = 1.
  - Method A (Young-diagram lexicographic rank, written from the paper alone) shares no code with
    the two solvers in `../conjecture2/`.
  - So all three conjectures of Curran-Gray-Locke-Low are false.
