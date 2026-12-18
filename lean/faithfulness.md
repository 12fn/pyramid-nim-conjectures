# Faithfulness: Lean definitions vs. the paper

Paper: S. J. Curran, D. Gray, S. C. Locke, R. M. Low, "Pyramid Nim", INTEGERS 22 (2022), #G2.
Quotes below are from the paper (https://math.colgate.edu/~integers/wg2/wg2.pdf).

The statements of the main theorems (`PyrNim/Main.lean`) use only the definitions in
`PyrNim/Game.lean` and `PyrNim/Pyramid.lean`. Those are the honest definitions. The efficient
encoding (`PyrNim/Code.lean`: ranks, bitmaps, masks, move kinds) appears only in proofs. It is
connected to the honest definitions by the theorem `PyrNim.Code.sound` (`PyrNim/Sound.lean`).

## The game (`PyrNim/Game.lean`)

| Paper | Lean | Notes |
|---|---|---|
| "A subdigraph H of D is undominated if there are no pairs of vertices x and y with x in V(H) and y in V(D) − V(H) such that yx is an arc of D." | `Undominated adj S H := H ⊆ S ∧ ∀ x ∈ H, ∀ y ∈ S, y ∉ H → ¬ adj y x` | D is the current digraph: the subdigraph induced on the set `S` of vertices that have not been removed. `adj y x` means that yx is an arc. |
| "directed path P, where P has at least one vertex" | `IsDirPath adj S p := p ≠ [] ∧ p.Nodup ∧ (∀ v ∈ p, v ∈ S) ∧ p.IsChain adj` | A path is a list of distinct vertices of the current digraph, with an arc from each vertex to the next one. A path with one vertex is allowed. |
| "Two players play Pyramid Nim on D by alternately removing the vertices of an undominated directed path P" | `Move adj S S' := ∃ p, IsDirPath adj S p ∧ Undominated adj S p.toFinset ∧ S' = S \ p.toFinset` | A position is identified with its remaining vertex set. The subdigraph is undominated as a vertex set; induced arcs are the only arcs that matter. |
| Definition 1: "The minimum excluded value (or mex) of a multiset of non-negative integers is the smallest non-negative integer which does not appear in the multiset." | `mex s := sInf sᶜ` | `mex_eq_of` and `mex_not_mem` (for finite `s`) are the two properties used. |
| Definition 2: "Gr(Γ) = mex{Gr(∆) : ∆ is an option of Γ}." | `grundy adj S`, by well-founded recursion on `S.card`; the theorem `grundy_eq` gives `grundy adj S = mex {m \| ∃ S', Move adj S S' ∧ grundy adj S' = m}` | The recursion carries the guard `S'.card < S.card`. Every move removes at least one vertex (`Move.card_lt`), so the guard is always satisfied, and `grundy_eq` states Definition 2 exactly. |
| "A player loses when there is no move remaining." | (normal play) | This is built into Definition 2: a position with no options has `mex ∅ = 0`. |

## The digraphs (`PyrNim/Pyramid.lean`)

| Paper | Lean | Notes |
|---|---|---|
| Definition 3: "The triangular pyramid of height n, denoted by T_n, is the directed acyclic graph, with n squares in the bottom row, that has vertices representing the squares in a 2-dimensional pyramid with a directed edge from square A to square B if square A sits partially on top of square B." | Vertices `Sq n` are the pairs (r, i) with 0 ≤ i ≤ r < n: square i (from the left) of row r (from the top). Row r has r+1 squares and the bottom row n − 1 has n. Arcs are given by `SitsOn A B := B.row = A.row + 1 ∧ \|A.left2 − B.left2\| < 2`. The position T_n is `T n := univ`. | `left2` is the x-coordinate of the left edge of a square, in half-square units. Row r is centred, so it starts at n − 1 − r. "Sits partially on top of" is read as: B is in the row directly below A, and the two squares overlap horizontally in a segment of positive length. `sitsOn_iff` turns this into coordinates: (a, b) → (a, b+1) and (a, b) → (a+1, b), where a and b are the numbers of squares to the left and to the right of the square in its row. |
| Grundy value of a digraph | `Gr S := grundy SitsOn S` | The digraph is the subdigraph of T_n induced on `S`. |
| Definition 6: "Let T_n^j denote the triangular pyramid of height n with the top j rows removed." | `Ttrunc n j := univ.filter (fun s => j ≤ s.row)` | |
| Definition 9: "M_n(k, ℓ) is the digraph T_n with an undominated path on n − k vertices removed from the left side of T_n followed by the removal of an undominated path on n − 1 − ℓ vertices on the right side. The result is a digraph with an undominated path on k vertices on the left side of M_n(k, ℓ) and an undominated path on ℓ vertices on the right side." | `M n k l := univ.filter (fun s => ¬ (s.idx = 0 ∧ s.row < n − k) ∧ ¬ (s.idx = s.row ∧ 1 ≤ s.row ∧ s.row ≤ n − 1 − l))` | The left side is the left edge (squares (r, 0)). An undominated path on n − k of its vertices must start at the top, so it is rows 0 … n−k−1. For k ≤ n − 1 that path removes the top square. What remains of the right side is then the right edge without the top, (r, r) for r ≥ 1, and the second path is its top n − 1 − ℓ squares, rows 1 … n−1−ℓ. What is left matches the definition: k squares on the left edge and ℓ on the right edge. |

Two checks of the reading of Definition 9 are proved in Lean (`PyrNim/Main.lean`):

* `M_14_13_10_two_moves`: M_14(13,10) is reached from T_14 by two legal moves. The first move
  removes the top square, which is an undominated path on 14 − 13 = 1 vertex of the left side. The
  second removes the right-edge squares of rows 1, 2 and 3, an undominated path on 14 − 1 − 10 = 3
  vertices.
* `options_T14`: the options of T_14 are exactly the M_14(13, ℓ), 0 ≤ ℓ ≤ 13, together with their
  mirror images. The paper's proof of Theorem 6 says the same thing: "The reachable positions from
  T_n are M_n(n − 1, k) for integers 0 ⩽ k ⩽ n − 1, up to isomorphism." Under any other reading of
  "left side" and "right side", this statement and Conjecture 3 would be about different digraphs.

## The statements (`PyrNim/Main.lean`)

| Paper | Lean |
|---|---|
| Conjecture 3: "Let n ⩾ 2 be an even integer and 0 ⩽ k ⩽ n − 1 be an integer. Then, Gr(M_n(n − 1, k)) = k − 1 if k is odd, and Gr(M_n(n − 1, k)) = k + 1 if k is even." | `Conjecture3 := ∀ n k, 2 ≤ n → Even n → k ≤ n − 1 → Gr (M n (n − 1) k) = if Odd k then k − 1 else k + 1`; `not_conjecture3 : ¬ Conjecture3` (witness n = 14, k = 10: `Gr_M_14_13_10 : Gr (M 14 13 10) = 15`) |
| Conjecture 1: "If k is an integer such that 0 ⩽ 2k ⩽ n, then Gr(T_n^{n−2k}) = 0 if n is odd, and Gr(T_n^{n−2k}) = 2k if n is even. If k is an integer such that 0 ⩽ 2k + 1 ⩽ n, then Gr(T_n^{n−2k−1}) = 1 if n is odd, and Gr(T_n^{n−2k−1}) = 2k if n is even." | `Conjecture1` (verbatim structure, n ≥ 1); `not_conjecture1` (witness n = 14, k = 6: `Gr_T14_2 : Gr (Ttrunc 14 2) = 10`, conjectured 12) |
| Theorem 6: "Suppose n is a positive integer, and suppose Conjectures 2 and 3 are true. Then Gr(T_n) = 1 if n is odd, and Gr(T_n) = n if n is even." | Only the conclusion is stated: `Theorem6Conclusion := ∀ n ≥ 1, Gr (T n) = if Odd n then 1 else n`. `not_theorem6Conclusion` uses the witness `Gr_T14 : Gr (T 14) = 13`. Theorem 6 itself is a conditional statement and is not refuted. Its hypothesis, Conjecture 3, is refuted by `not_conjecture3`. |

M_n(k, ℓ) appears in Definition 9 only for n ⩾ 3, while Conjecture 3 allows n ⩾ 2. The Lean
`Conjecture3` uses the same formula for `M` at n = 2. This makes no difference to the
refutation, whose witness has n = 14.

## Where the efficient checker enters

`PyrNim/Moves.lean` proves `move_pos_iff` for every n, from the honest definitions. Let `pos n λ`
be T_n minus a Young diagram λ inside the staircase. Its moves are exactly the row moves (raise
one λ_a) and the column moves (lengthen one column of λ), each under stated side conditions. The
reason is that an undominated directed path cannot turn.

`PyrNim/Sound.lean` proves `sound` from the honest definitions. Suppose the kernel checks in
`PyrNim/Check*.lean` pass; these are bitwise identities on natural numbers. Then for every valid λ
and every v, if bit `rank λ` of `bv v` is set, `Gr (pos 14 λ) = v`. The proof is by strong
induction on the number of squares and uses only `grundy_eq_of` / Definition 2.

The rank table `Ptab` and the bitmaps `bv v` are data. Every property of the rank table that the
proof uses is checked by `decide` (`sz_rec`, `sz_last`, `P_mono`, `P_step`). The bitmaps are
loaded from `data/B*.bin` by a small elaborator command (`PyrNim/Load.lean`). That command only
creates `def B.. : ℕ := <literal>`, and the soundness proof assumes nothing about the literal.
