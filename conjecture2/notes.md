# Pyramid Nim: Conjecture 2 is false at height 21

Source: S. J. Curran, D. Gray, S. C. Locke, R. M. Low, *Pyramid Nim*, Integers 22 (2022) #G2
(Conjectures 1, 2, 3; Theorem 6, which is conditional on Conjectures 2 and 3).

Status in one paragraph. All three conjectures of the paper are false. Conjectures 1 and 3 fail at n = 14 (found by the
first computation in `../verify/`, reproduced here). **Conjecture 2 holds for every odd n ≤ 19 and fails at n = 21**: Gr(M_21(k,k)) = 4, 5, 0, 4
for k = 8, 9, 12, 13 (the conjecture says 1). The conclusion of Theorem 6 for odd n, Gr(T_n) = 1, still holds for
every odd n ≤ 21; it is now an open statement with no conditional proof behind it. Nothing here is checked in Lean.
Everything computational is outside Lean; the paper proofs below are short and argued on paper only.

Notation. Cell (r,i), 1 ≤ r ≤ n, 0 ≤ i ≤ n−r, is the interval [i, i+r−1] of {0..n−1}; row r is counted from the
bottom. Arcs (r,i) → (r−1,i) and (r,i) → (r−1,i+1). The parents of (r,i) are (r+1,i−1) and (r+1,i).
M_n(k,l) (0 ≤ k,l ≤ n−1) is T_n minus the cells (r,0), r > k, minus the cells (r,n−r), l < r ≤ n−1.
U_n = M_n(n−1,n−1) is T_n minus its top cell.

---------------------------------------------------------------------------------------------------------------

## 1. Proved (on paper, not formalized)

**Lemma A (positions).** The positions reachable from T_n are exactly the down-closed sets of cells. They are the
vectors h[0..n−1] with 0 ≤ h[i] ≤ n−i and h[i+1] ≥ h[i]−1, where column i holds the cells (r,i), r ≤ h[i].
*Proof.* If v stays and a child c of v is removed, then c lies on the removed path and is dominated by v, which
is not allowed; so down-closed sets go to down-closed sets. Conversely any down-closed set is reached by removing
maximal cells one at a time. A set is down-closed iff each column is an initial segment and (r,i) present implies
(r−1,i+1) present, which is h[i+1] ≥ h[i]−1. ∎

**Lemma B (components).** Columns i and i+1 lie in the same connected component iff h[i] ≥ 2. So a position is the
disjoint sum of the runs h[a..b] with h[b] = 1 and h[j] ≥ 2 for a ≤ j < b, and its value is the XOR of their values.
*Proof.* An arc between a column ≤ i and a column > i is (r,i) → (r−1,i+1) with r ≥ 2. Each column is a chain. ∎

**Lemma C (moves in heights).** The top cell (r,i), r = h[i], is a source iff i = 0 or h[i−1] ≤ r. After removing
(r,i) as the last cell of a path, the path may continue to (r−1,i) iff r > 1 and (i = 0 or h[i−1] < r) (current
heights), and to (r−1,i+1) iff r > 1 and h[i+1] = r−1. (Direct from the list of parents.)

**Lemma D (options of T_n; the paper uses this in Theorem 6).** The options of T_n are M_n(k,n−1) and M_n(n−1,k),
0 ≤ k ≤ n−1. Hence Gr(T_n) = 1 iff some option has value 0 and no option has value 1. The options of U_n are M_n(k,n−1), M_n(n−1,k) with k ≤ n−2, so Gr(U_n) = 0 iff Gr(M_n(n−1,k)) ≠ 0 for
all k ≤ n−2.

**Lemma E (small and extreme k).** M_n(0,0) is a copy of T_{n−2}. M_n(1,l) = M_n(0,l) + (one isolated cell), so
Gr(M_n(1,1)) = Gr(M_n(0,0)) = Gr(T_{n−2}). M_n(n−2,n−2) is the bottom n−2 rows of T_n. So Conjecture 2 at
k ∈ {0,1} says exactly Gr(T_{n−2}) = 1, and at k = n−2 it is the case m = n−2 of Conjecture 1.

**Lemma F (off-diagonal for free).** For k' < k ≤ n−2: M_n(k',k) has the option M_n(k',k'), so
Gr(M_n(k',k)) ≠ Gr(M_n(k',k')). In particular once Gr(M_n(k',k')) = 1 for all k' < k, no flap move from M_n(k,k)
reaches value 1.

**Proposition R (what Conjecture 2 really needs).** Let n ≥ 5 be odd. For k ≤ n−3 and a ≤ n−3 let X_n(k,a) be
M_n(k,k) minus the cells (r,1), r > a (heights: h[0] = k, h[1] = a, the rest as in M_n(k,k)); let
W_n(k) = X_n(k,n−3) = M_n(k,k) minus the top cell (n−2,1) of its inner copy of T_{n−2}; let
A_k = { a : max(k,1)−1 ≤ a ≤ n−4 }.
1. For k ≤ n−3 the options of M_n(k,k) are: M_n(k',k) and M_n(k,k') (k' < k); W_n(k); X_n(k,a) and its mirror
   image, a ∈ A_k. The options of W_n(k) are: W-type positions with one flap lowered to k' < k; X_n(k,a) and its
   mirror image, a ∈ A_k.
2. If Gr(X_n(k,a)) ≥ 2 for all k ≤ k0 ≤ n−3 and all a ∈ A_k, then Gr(W_n(k)) = 0 and Gr(M_n(k,k)) = 1 for all
   k ≤ k0. (So removing the central top cell is then a winning move from M_n(k,k).)

*Proof.* (1) By Lemma C. In M_n(k,k), k ≤ n−3, the sources are (k,0), (k,n−k) and c = (n−2,1). From (k,0) a path
can only run down column 0, because the other parent (ρ,1) of (ρ−1,1) is an inner cell and is present; this gives
M_n(k',k). From c, going left, the path runs down the cells (r,1); (r,1) can be taken iff its other parent (r+1,0)
is absent, i.e. r ≥ k; a step from (r,1) to (r−1,2) is blocked by the inner cell (r,2). Stopping at row r leaves
X_n(k,r−1) (r = n−2 gives W_n(k)), and r ranges over max(k,1) ≤ r ≤ n−2. Going right from c is the mirror image
(the first cell (n−3,2) has other parent (n−2,2), a right-edge cell, absent since k ≤ n−3). For W_n(k) the same
analysis applies with sources (k,0), (k,n−k), (n−3,1), (n−3,2). The option lists were also confirmed by brute-force
move generation for n ≤ 13 (`reduction.py`).
(2) Induction on k. Every option of W_n(k) is nonzero: a W-type position with flaps (k',k) has the option
W_n(k') = 0 (lower the other flap), and the X's are nonzero by hypothesis; so Gr(W_n(k)) = 0. Then M_n(k,k) has an
option of value 0, its flap options are ≠ 1 by Lemma F and induction, and the X's are ≠ 1; so Gr(M_n(k,k)) = 1. ∎

Proposition R is a sufficient condition, not an equivalence. Its hypothesis holds for odd n ≤ 19 and fails at
n = 21 (Section 2).

---------------------------------------------------------------------------------------------------------------

## 2. Computer-checked (outside Lean), with ranges

Method. By Lemmas A and B a component of width w is a sequence g = h−1 with g[w−1] = 0, g[j] ≥ 1, g[j+1] ≥ g[j]−1;
there are Catalan(w−1) of them. The Grundy value of every component of width ≤ N is stored in one byte at its
lexicographic rank (9.0 GB for N = 21, 33 GB for N = 22). Three programs:
- `pyrbig.cpp` / `pyrbig2.cpp` + `pyrtab.h`: height encoding, lexicographic rank, lazy parallel fill.
- `pyr2.cpp`: written separately; right-end encoding E[i] = i + h[i], colexicographic rank with its own counting
  table, its own move code. Shares no code with the first.
- `verify.cpp` + `verifyfn.h`: move generation straight from the definition on the explicit cell set (remove a
  directed path such that no remaining cell outside it has an arc into it), components by flood fill, then checks
  "stored value = mex of the option values" entry by entry. If every entry passes, the table is the Grundy function.

What was checked.
- **n ≤ 19: full table verified by the definition-level checker**, all 656,043,857 components of width ≤ 19,
  0 mismatches (`verify19.out`). (The checker flags a deliberately corrupted byte; tested.)
- **n ≤ 21: the two solvers give identical tables**: for every width ≤ 21 the same position-dependent 64-bit
  fingerprint of the whole table (sum of (value+1)·hash(heights)) and the same value histogram
  (`run22.out` vs `pyr2_21.out`). Width 21 has 6,564,120,420 components.
- n = 20, 21, 22: definition-level check on 20,000,000 pseudo-randomly sampled components of each width, 0 mismatches
  (`run22.out`, lines starting `width`). This is a sample, not a full check.
- Agreement with the output of the first solver (`../verify/pyr.cpp`) for n ≤ 17 (Gr(T_n) and all printed lists).
- Same author for all three programs. A blind rerun by someone else has not been done for n = 20, 21.

Results.

| n | Gr(T_n) | Conj. 2 (n odd) | notes |
|---|---|---|---|
| 3, 5, …, 19 | 1 | holds | Gr(M_n(k,k)) = 1 for k ≤ n−2, Gr(U_n) = 0 |
| **21** | 1 | **fails** | Gr(M_21(k,k)), k = 0..19: 1 1 1 1 1 1 1 1 **4 5** 1 1 **0 4** 1 1 1 1 1 1; Gr(U_21) = 0 |
| 2, 4, …, 12 | n | | Conj. 1 and 3 hold |
| 14 | 13 | | |
| 16 | 16 | | Conj. 1, 3 fail although Gr(T_16) = 16 |
| 18 | 10 | | |
| 20 | 9 | | |
| 22 | 10 | | first solver only (24,466,267,020 components of width 22), plus the 2×10^7 sample check |

- Smallest failure of Conjecture 2: n = 21, k = 8. Direct reasons visible in the table of Gr(M_21(k,l))
  (`run22.out`, line n=21, "matrix"): M_21(8,9) has value 1 and has M_21(8,8) as an option (Lemma F), so
  Gr(M_21(8,8)) ≠ 1; M_21(12,12) has value 0
  (a P-position); Gr(M_21(8,13)) = Gr(M_21(9,14)) = 0.
- Options of T_21, Gr(M_21(20,k)), k = 0..20: 9 8 25 27 23 10 16 24 17 19 15 12 14 20 5 21 3 6 2 4 0. No 1, one 0,
  so Gr(T_21) = 1. The paper's argument for "no 1" (the option M(k,k) has value 1) no longer applies at
  k = 8, 9, 12, 13; the values there are 17, 19, 14, 20 anyway.
- Conjecture 1 for odd n (bottom m rows have value m mod 2) holds for every m and every odd n ≤ 21.
- Conjecture 1 for even n (value 2⌊m/2⌋): first failing m is 12 (n = 14), 12 (n = 16), 13 (n = 18), 10 (n = 20),
  12 (n = 22); no failure with m ≤ 9 for n ≤ 22. Conjecture 3 (Gr(M_n(n−1,k)) = k xor 1): first failing k is 10, 9, 8, 8, 8 for
  n = 14, 16, 18, 20, 22; no failure with k ≤ 7 for n ≤ 22. The option values of T_n are a permutation of 0..n−1 for
  n ≤ 12 and n = 16, not for n = 14, 18, 20, 22.
- Proposition R's hypothesis (Gr X_n(k,a) ≥ 2): holds for odd n ≤ 19 (`reduction.py 19`); at n = 21 the minimum
  is 0 and W_21(k) = 0 for only 17 of the 19 values k ≤ 18 (`run22.out`).
- "Two Nim heaps" law. Gr(M_n(k,l)) = Gr(T_{n−2}) xor k xor l (k,l ≤ n−2), and for odd n Gr(M_n(n−1,l)) = (n−1) xor l:
  exact for n = 3, 4, 5, 7, 8, 9; number of failing pairs k ≤ l for odd n = 11, 13, 15, 17, 19: 2, 5, 28, 79, 116
  (`expl4.py`). For odd n ≤ 21 every pair with k, l ≤ 7 still obeys it (checked on the matrices). The diagonal of
  this law is Conjecture 2, and it is the last part to break.
- Symmetric positions, odd n. An earlier hypothesis H (value 1 if a central cell is a source, else 0): failures among
  symmetric positions 0 (n ≤ 11), 12 of 3432 (n = 13), 66 of 12870 (n = 15), 493 of 48620 (n = 17) (`expl6.py`).
  The two-level analogue of Conjecture 2 (two nested pairs of flaps around a full T_{n−4}) already fails at n = 13:
  flaps of heights 2 and 4 around T_9 give value 5.
- No proof of "Gr(s) = [central source]" can rest on symmetric positions only: the largest family closed under
  "any move, then a reply to a symmetric position" contains no M_n(k,k) for odd 5 ≤ n ≤ 15 (`symw.cpp`).
- Size of a second-player strategy for U_n (set of P-positions closed under a chosen reply to every move, components
  up to mirror image, equal pairs cancelled, greedy choice): 2, 6, 29, 230, 2278, 25341 for n = 3..13 (`fam.cpp`).
  About ×10 per step: no small explicit strategy.

---------------------------------------------------------------------------------------------------------------

## 3. Conjectured / open (nothing here is proved)

- **Open: Gr(T_n) = 1 for all odd n.** True for odd n ≤ 21. By Lemma D it is equivalent to: Gr(U_n) = 0 and
  Gr(M_n(n−1,k)) ≠ 1 for k ≤ n−2. The paper's route through Conjecture 2 is dead from n = 21 on. Given that every
  other regularity seen for small n has broken (at 13, 14, 21), I would not bet on it.
- Open: bottom m rows of T_n have value m mod 2 for all odd n (Conjecture 1, odd half). True for odd n ≤ 21.
- Open: is Conjecture 1 for even n true for each fixed small m (m = 4 is the first unproved case; true for n ≤ 22)?
  Is Conjecture 3 true for fixed k ≤ 7? Both are only observations up to n = 22.
- Even n: no pattern found for Gr(T_n): 2, 4, 6, 8, 10, 12, 13, 16, 10, 9, 10 for n = 2..22.
- n = 23 is out of reach with this layout (124 GB at one byte per component). Mirror reduction and 5-bit packing would
  shrink it (my rough guess: 40 GB, a day on 6 cores); not attempted, numbers not measured.

## 4. Gaps

- No Lean. The disproofs are finished computations, certified by a full definition-level check only up to n = 19;
  for n = 20, 21 by two separately written solvers with identical tables plus a 2×10^7 sample per width.
- All programs are by one author; an independent blind rerun of n = 21 is still worth having before publishing.
- Lemma B's count Catalan(w−1) and the ranking are standard; the rank/unrank round trip was checked for every
  index of width ≤ 19.
- Literature: not rechecked here (an earlier search found no follow-up work).

## 5. Reproduce

```sh
cd conjecture2
g++ -O2 -march=native -fopenmp -o pyrbig  pyrbig.cpp     # first solver
g++ -O2 -march=native -fopenmp -o pyrbig2 pyrbig2.cpp    # same + matrices, fingerprints, sample check
g++ -O2 -march=native -fopenmp -o pyr2    pyr2.cpp       # second solver
g++ -O2 -march=native -fopenmp -o verify  verify.cpp     # definition-level checker
nice ./pyrbig 21 6 - tab19.bin 19 > run21.out            # 9 GB RAM, about 25 min on 6 cores; writes tab19.bin (656 MB)
nice ./pyr2 21 6 > pyr2_21.out                           # 9 GB RAM, about 18 min
nice ./verify tab19.bin 19 6 0 > verify19.out            # about 35 min
nice ./pyrbig2 22 6 tab19.bin > run22.out                # 33 GB RAM, about 95 min; n = 21 line after about 25 min
python3 reduction.py 19; python3 expl4.py; python3 expl6.py 13 15 17   # need tab19.bin
```
