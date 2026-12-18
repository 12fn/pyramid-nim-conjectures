/-
The triangular pyramid T_n (Definition 3), the digraphs T_n^j (Definition 6) and M_n(k,ℓ)
(Definition 9) of Curran–Gray–Locke–Low, "Pyramid Nim", INTEGERS 22 (2022) #G2, and the
description of the positions reachable from T_n and of their moves.
-/
import PyrNim.Game

namespace PyrNim

open Finset

/-- The squares of the 2-dimensional pyramid with `n` squares in its bottom row.  `⟨(r, i), _⟩` is
square number `i` (from the left, `0 ≤ i ≤ r`) of row `r` (from the top: row 0 is the single top
square, row `n - 1` is the bottom row with `n` squares). -/
abbrev Sq (n : ℕ) := {p : Fin n × Fin n // p.2.val ≤ p.1.val}

namespace Sq
variable {n : ℕ}

/-- row of the square, counted from the top (0 = top). -/
def row (s : Sq n) : ℕ := s.1.1.val
/-- position of the square in its row, counted from the left (0 = leftmost). -/
def idx (s : Sq n) : ℕ := s.1.2.val
/-- Horizontal position of the left edge of the square, in units of half a square: row `r`
is centred, so it starts `n - 1 - r` half-squares to the right of the bottom row. -/
def left2 (s : Sq n) : ℤ := ((n - 1 - s.row : ℕ) : ℤ) + 2 * (s.idx : ℤ)

/-- number of squares to the left of `s` in its row. -/
def a (s : Sq n) : ℕ := s.idx
/-- number of squares to the right of `s` in its row. -/
def b (s : Sq n) : ℕ := s.row - s.idx

theorem row_lt (s : Sq n) : s.row < n := s.1.1.isLt
theorem idx_le (s : Sq n) : s.idx ≤ s.row := s.2
theorem a_add_b (s : Sq n) : s.a + s.b = s.row := by
  have := s.idx_le; unfold a b; omega
theorem a_add_b_lt (s : Sq n) : s.a + s.b < n := by
  rw [a_add_b]; exact s.row_lt

theorem ext_ab {s t : Sq n} (ha : s.a = t.a) (hb : s.b = t.b) : s = t := by
  have h1 := s.a_add_b; have h2 := t.a_add_b
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext; change s.row = t.row; omega
  · apply Fin.ext; exact ha

/-- the square with `a` squares to its left and `b` to its right. -/
def mk (a b : ℕ) (h : a + b < n) : Sq n := ⟨(⟨a + b, h⟩, ⟨a, by omega⟩), by simp⟩

@[simp] theorem mk_a (a b : ℕ) (h : a + b < n) : (mk a b h).a = a := rfl
@[simp] theorem mk_b (a b : ℕ) (h : a + b < n) : (mk a b h).b = b := by
  simp [mk, Sq.b, row, idx]
@[simp] theorem mk_row (a b : ℕ) (h : a + b < n) : (mk a b h).row = a + b := rfl

end Sq

/-- **Definition 3.** "The triangular pyramid of height n, denoted by T_n, is the directed acyclic
graph, with n squares in the bottom row, that has vertices representing the squares in a
2-dimensional pyramid with a directed edge from square A to square B if square A sits partially
on top of square B."

`SitsOn A B`: square `B` is in the row directly below `A`, and the two squares overlap
horizontally in a segment of positive length. -/
def SitsOn {n : ℕ} (A B : Sq n) : Prop := B.row = A.row + 1 ∧ |A.left2 - B.left2| < 2

instance {n : ℕ} : DecidableRel (@SitsOn n) := fun _ _ => by unfold SitsOn; infer_instance

/-- In coordinates: square `(a, b)` sits on `(a, b+1)` and on `(a+1, b)`, the two squares of the
next row below it. -/
theorem sitsOn_iff {n : ℕ} (A B : Sq n) :
    SitsOn A B ↔ (B.a = A.a ∧ B.b = A.b + 1) ∨ (B.a = A.a + 1 ∧ B.b = A.b) := by
  have hA := A.row_lt; have hB := B.row_lt; have iA := A.idx_le; have iB := B.idx_le
  unfold SitsOn Sq.left2 Sq.a Sq.b
  rw [abs_lt]
  constructor
  · rintro ⟨h1, h2, h3⟩
    push_cast [show A.row ≤ n - 1 by omega, show B.row ≤ n - 1 by omega] at h2 h3
    omega
  · intro h
    refine ⟨by omega, ?_, ?_⟩ <;>
    push_cast [show A.row ≤ n - 1 by omega, show B.row ≤ n - 1 by omega] <;> omega

/-- The digraph T_n as a Pyramid Nim position: all squares. -/
def T (n : ℕ) : Finset (Sq n) := univ

/-- Pyramid Nim on (subdigraphs of) T_n: the Grundy value of the subdigraph of T_n induced on `S`. -/
noncomputable abbrev Gr {n : ℕ} (S : Finset (Sq n)) : ℕ := grundy (@SitsOn n) S

/-- **Definition 6.** T_n^j: the triangular pyramid of height n with the top j rows removed. -/
def Ttrunc (n j : ℕ) : Finset (Sq n) := univ.filter (fun s => j ≤ s.row)

/-- **Definition 9.** "Let n ⩾ 3 be an integer and 0 ⩽ k, ℓ ⩽ n−1 be integers. The digraph
M_n(k, ℓ) is the digraph T_n with an undominated path on n − k vertices removed from the left side
of T_n followed by the removal of an undominated path on n − 1 − ℓ vertices on the right side. The
result is a digraph with an undominated path on k vertices on the left side of M_n(k, ℓ) and an
undominated path on ℓ vertices on the right side."

The left side of T_n is the left edge, the squares `(r, 0)` (row `r`, leftmost), `r = 0..n-1`;
the only undominated path on `n - k` of its vertices is the top `n - k` of them, rows
`0 .. n-k-1`.  For `k ≤ n - 1` this removes the top square; the right side that is left is the
right edge without its top square, the squares `(r, r)`, `r = 1..n-1`, and the undominated path on
`n - 1 - ℓ` of them is the top part, rows `1 .. n-1-ℓ`.  What is left on the left side is the
`k` squares `(r, 0)`, `r ≥ n - k`, and on the right side the `ℓ` squares `(r, r)`, `r ≥ n - ℓ`,
as the definition says.  (`M_14_13_10_two_moves` in `Main.lean` checks for the instance used
there that these are two legal moves.)  This is also the reading under which the proof of
Theorem 6 works: the options of T_n are, up to reflection, the M_n(n − 1, k). -/
def M (n k l : ℕ) : Finset (Sq n) :=
  univ.filter (fun s => ¬ (s.idx = 0 ∧ s.row < n - k) ∧ ¬ (s.idx = s.row ∧ 1 ≤ s.row ∧ s.row ≤ n - 1 - l))

/-! ## Positions reachable from T_n: T_n minus a Young diagram -/

/-- `pos n lam`: T_n minus the squares `(a, b)` with `b < lam a`, i.e. minus the first `lam a`
squares of the diagonal line of squares that have exactly `a` squares to their left. -/
def pos (n : ℕ) (lam : ℕ → ℕ) : Finset (Sq n) := univ.filter (fun s => lam s.a ≤ s.b)

/-- `lam` is a Young diagram inside the staircase of T_n. -/
structure Valid (n : ℕ) (lam : ℕ → ℕ) : Prop where
  anti : ∀ a, lam (a + 1) ≤ lam a
  bound : ∀ a, lam a ≤ n - a

/-- raise `lam a` to `w` -/
def rowUpd (lam : ℕ → ℕ) (a w : ℕ) : ℕ → ℕ := fun j => if j = a then w else lam j

/-- the row move: the squares `(a, b)`, `lam a ≤ b < w`, form an undominated directed path. -/
def RowOK (n : ℕ) (lam : ℕ → ℕ) (a w : ℕ) : Prop :=
  lam a < w ∧ w + a ≤ n ∧ (a = 0 ∨ w ≤ lam (a - 1))

/-- add one square to each of the rows `a .. a+len-1` of `lam` -/
def colUpd (lam : ℕ → ℕ) (a len : ℕ) : ℕ → ℕ :=
  fun j => if a ≤ j ∧ j < a + len then lam a + 1 else lam j

/-- the column move: the squares `(j, lam a)`, `a ≤ j < a + len`, form an undominated directed
path. -/
def ColOK (n : ℕ) (lam : ℕ → ℕ) (a len : ℕ) : Prop :=
  1 ≤ len ∧ (∀ j, a ≤ j → j < a + len → lam j = lam a) ∧ a + len + lam a ≤ n ∧
    (a = 0 ∨ lam a < lam (a - 1))

theorem Valid.rowUpd {n : ℕ} {lam : ℕ → ℕ} (hv : Valid n lam) {a w : ℕ} (h : RowOK n lam a w) :
    Valid n (rowUpd lam a w) := by
  obtain ⟨h1, h2, h3⟩ := h
  constructor
  · intro j
    unfold PyrNim.rowUpd
    by_cases hj1 : j + 1 = a
    · subst hj1
      rw [if_pos rfl, if_neg (by omega)]
      rcases h3 with h3 | h3
      · omega
      · simpa using h3
    · rw [if_neg hj1]
      by_cases hj : j = a
      · subst hj; rw [if_pos rfl]; have := hv.anti j; omega
      · rw [if_neg hj]; exact hv.anti j
  · intro j
    have := hv.bound j
    unfold PyrNim.rowUpd
    split_ifs with hj
    · subst hj; omega
    · omega

theorem Valid.colUpd {n : ℕ} {lam : ℕ → ℕ} (hv : Valid n lam) {a len : ℕ}
    (h : ColOK n lam a len) : Valid n (colUpd lam a len) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  constructor
  · intro j
    have := hv.anti j
    unfold PyrNim.colUpd
    split_ifs with h5 h6 h6
    · omega
    · have : j + 1 = a := by omega
      subst this
      rcases h4 with h4 | h4
      · omega
      · simp at h4; omega
    · have := h2 j (by omega) (by omega); omega
    · omega
  · intro j
    have := hv.bound j
    unfold PyrNim.colUpd
    split_ifs with h5
    · omega
    · omega

end PyrNim
