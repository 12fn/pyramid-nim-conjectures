/-
Main results: Grundy values of T_14, M_14(13, k) and T_14^1, T_14^2 for Pyramid Nim, and the
refutation of Conjecture 3 (and of Conjecture 1 and of the even case of the conclusion of
Theorem 6) of Curran–Gray–Locke–Low, "Pyramid Nim", INTEGERS 22 (2022) #G2.
-/
import PyrNim.Sound
import PyrNim.Check00
import PyrNim.Check01
import PyrNim.Check02
import PyrNim.Check03
import PyrNim.Check04
import PyrNim.Check05
import PyrNim.Check06
import PyrNim.Check07
import PyrNim.Check08
import PyrNim.Check09
import PyrNim.Check10
import PyrNim.Check11
import PyrNim.Check12
import PyrNim.Check13
import PyrNim.Check14
import PyrNim.Check15
import PyrNim.Check16
import PyrNim.Check17
import PyrNim.Check18
import PyrNim.Check19
import PyrNim.CheckCover

set_option linter.unnecessarySeqFocus false

namespace PyrNim

open Code

/-- All kernel checks of the certificate passed. -/
theorem checks : Checks where
  cover := chkCover
  opt v hv := by
    match v, hv with
    | 0, _ => exact chk00
    | 1, _ => exact chk01
    | 2, _ => exact chk02
    | 3, _ => exact chk03
    | 4, _ => exact chk04
    | 5, _ => exact chk05
    | 6, _ => exact chk06
    | 7, _ => exact chk07
    | 8, _ => exact chk08
    | 9, _ => exact chk09
    | 10, _ => exact chk10
    | 11, _ => exact chk11
    | 12, _ => exact chk12
    | 13, _ => exact chk13
    | 14, _ => exact chk14
    | 15, _ => exact chk15
    | 16, _ => exact chk16
    | 17, _ => exact chk17
    | 18, _ => exact chk18
    | 19, _ => exact chk19
    | _ + 20, h => exact absurd h (by omega)

/-- The Grundy value of every position reachable from T_14 is read off the bitmaps. -/
theorem Gr_pos_of_bit {lam : ℕ → ℕ} (hv : Valid 14 lam) {v : ℕ}
    (hb : (bv v).testBit (rank lam) = true) : Gr (pos 14 lam) = v :=
  sound checks lam hv v hb

/-! ### The positions -/

/-- empty diagram: the whole pyramid -/
def lamT : ℕ → ℕ := fun _ => 0

/-- M_14(13, l) = T_14 minus the top square and minus the 13 - l squares below it on the right
edge: in diagram form, `lam a = 1` for `a ≤ 13 - l`. -/
def lamM (l : ℕ) : ℕ → ℕ := fun a => if a ≤ 13 - l then 1 else 0

/-- T_14^j = T_14 minus its top j rows: the staircase `lam a = j - a`. -/
def lamTr (j : ℕ) : ℕ → ℕ := fun a => j - a

theorem valid_lamT : Valid 14 lamT := ⟨fun _ => le_rfl, fun a => by simp [lamT]⟩
theorem valid_lamM (l : ℕ) : Valid 14 (lamM l) :=
  ⟨fun a => by unfold lamM; split_ifs <;> omega, fun a => by unfold lamM; split_ifs <;> omega⟩
theorem valid_lamTr {j : ℕ} (hj : j ≤ 14) : Valid 14 (lamTr j) :=
  ⟨fun a => by unfold lamTr; omega, fun a => by unfold lamTr; omega⟩

theorem pos_lamT : pos 14 lamT = T 14 := by
  ext s; simp [pos, T, lamT]

theorem pos_lamM {l : ℕ} (hl : l ≤ 13) : pos 14 (lamM l) = M 14 13 l := by
  have key : ∀ i r : ℕ, i ≤ r → r < 14 → ((if i ≤ 13 - l then 1 else 0) ≤ r - i ↔
      ¬(i = 0 ∧ r < 14 - 13) ∧ ¬(i = r ∧ 1 ≤ r ∧ r ≤ 14 - 1 - l)) := by
    intro i r h1 h2
    by_cases h : i ≤ 13 - l <;> simp only [h, if_true, if_false] <;> omega
  ext s
  rw [mem_pos, M, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, lamM, Sq.a, Sq.b]
  exact key _ _ s.idx_le s.row_lt

theorem pos_lamTr (j : ℕ) : pos 14 (lamTr j) = Ttrunc 14 j := by
  have key : ∀ i r : ℕ, i ≤ r → (j - i ≤ r - i ↔ j ≤ r) := by intro i r h; omega
  ext s
  rw [mem_pos, Ttrunc, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, lamTr, Sq.a, Sq.b]
  exact key _ _ s.idx_le


/-! ### The options of T_14 -/

/-- left-right mirror image of a square: `(r, i) ↦ (r, r - i)`; it swaps `a` and `b`. -/
def Sq.reflect {n : ℕ} (s : Sq n) : Sq n :=
  ⟨(s.1.1, ⟨s.1.1.val - s.1.2.val, by have := s.1.1.isLt; omega⟩), by simp⟩

@[simp] theorem Sq.reflect_a {n : ℕ} (s : Sq n) : s.reflect.a = s.b := rfl
@[simp] theorem Sq.reflect_b {n : ℕ} (s : Sq n) : s.reflect.b = s.a := by
  have := s.idx_le
  simp only [Sq.reflect, Sq.b, Sq.a, Sq.row, Sq.idx]; unfold Sq.idx Sq.row at this; omega
theorem Sq.reflect_reflect {n : ℕ} (s : Sq n) : s.reflect.reflect = s :=
  Sq.ext_ab (by simp) (by simp)

/-- **The options of T_14** are exactly the digraphs M_14(13, ℓ), 0 ≤ ℓ ≤ 13, and their mirror
images, as the proof of Theorem 6 in the paper says ("The reachable positions from T_n are
M_n(n − 1, k) for integers 0 ⩽ k ⩽ n − 1, up to isomorphism"). This confirms the reading of
Definition 9 used for `M`. -/
theorem options_T14 (S' : Finset (Sq 14)) :
    Move SitsOn (T 14) S' ↔ ∃ l ≤ 13, S' = M 14 13 l ∨ S' = (M 14 13 l).image Sq.reflect := by
  have hcol : ∀ len, 1 ≤ len → len ≤ 14 → colUpd lamT 0 len = lamM (14 - len) := by
    intro len h1 h2; funext j
    simp only [colUpd, lamT, lamM]
    by_cases h : j < len
    · rw [if_pos ⟨by omega, by omega⟩, if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
  have hrow : ∀ w, 1 ≤ w → w ≤ 14 →
      pos 14 (rowUpd lamT 0 w) = (M 14 13 (14 - w)).image Sq.reflect := by
    intro w h1 h2
    rw [← pos_lamM (by omega)]
    ext s
    have key : ∀ x y : ℕ, ((if x = 0 then w else 0) ≤ y ↔ (if y ≤ 13 - (14 - w) then 1 else 0) ≤ x) := by
      intro x y
      by_cases hx : x = 0 <;> by_cases hy : y ≤ 13 - (14 - w) <;> simp [hx, hy] <;> omega
    rw [mem_pos, Finset.mem_image]
    constructor
    · intro h
      refine ⟨s.reflect, ?_, Sq.reflect_reflect s⟩
      rw [mem_pos]; simp only [lamM, Sq.reflect_a, Sq.reflect_b]
      exact (key _ _).1 (by simpa [rowUpd, lamT] using h)
    · rintro ⟨t, ht, rfl⟩
      rw [mem_pos] at ht
      simp only [rowUpd, lamT, Sq.reflect_a, Sq.reflect_b]
      exact (key _ _).2 (by simpa [lamM] using ht)
  rw [← pos_lamT, move_pos_iff valid_lamT]
  constructor
  · rintro (⟨a, w, ⟨h1, h2, h3⟩, rfl⟩ | ⟨a, len, ⟨h1, -, h3, h4⟩, rfl⟩)
    · have ha : a = 0 := by rcases h3 with h3 | h3 <;> simp [lamT] at * <;> omega
      subst ha
      simp only [lamT] at h1 h2
      exact ⟨14 - w, by omega, Or.inr (by rw [hrow w (by omega) (by omega)])⟩
    · have ha : a = 0 := by rcases h4 with h4 | h4 <;> simp [lamT] at * <;> omega
      subst ha
      simp only [lamT] at h3
      refine ⟨14 - len, by omega, Or.inl ?_⟩
      rw [hcol len h1 (by omega), pos_lamM (by omega)]
  · rintro ⟨l, hl, rfl | rfl⟩
    · right
      refine ⟨0, 14 - l, ⟨by omega, fun j _ _ => rfl, by simp only [lamT]; omega, Or.inl rfl⟩, ?_⟩
      rw [hcol _ (by omega) (by omega), show 14 - (14 - l) = l by omega, pos_lamM hl]
    · left
      refine ⟨0, 14 - l, ⟨by simp only [lamT]; omega, by omega, Or.inl rfl⟩, ?_⟩
      rw [hrow _ (by omega) (by omega), show 14 - (14 - l) = l by omega]

/-! ### Grundy values (each is one kernel-evaluated bit of the checked certificate) -/

theorem Gr_T14 : Gr (T 14) = 13 := by
  rw [← pos_lamT]; exact Gr_pos_of_bit valid_lamT (by decide +kernel)

theorem Gr_M_14_13_10 : Gr (M 14 13 10) = 15 := by
  rw [← pos_lamM (by norm_num)]; exact Gr_pos_of_bit (valid_lamM 10) (by decide +kernel)

theorem Gr_M_14_13_11 : Gr (M 14 13 11) = 11 := by
  rw [← pos_lamM (by norm_num)]; exact Gr_pos_of_bit (valid_lamM 11) (by decide +kernel)

theorem Gr_M_14_13_12 : Gr (M 14 13 12) = 12 := by
  rw [← pos_lamM (by norm_num)]; exact Gr_pos_of_bit (valid_lamM 12) (by decide +kernel)

theorem Gr_M_14_13_13 : Gr (M 14 13 13) = 10 := by
  rw [← pos_lamM (by norm_num)]; exact Gr_pos_of_bit (valid_lamM 13) (by decide +kernel)

theorem Gr_T14_1 : Gr (Ttrunc 14 1) = 10 := by
  rw [← pos_lamTr]; exact Gr_pos_of_bit (valid_lamTr (by norm_num)) (by decide +kernel)

theorem Gr_T14_2 : Gr (Ttrunc 14 2) = 10 := by
  rw [← pos_lamTr]; exact Gr_pos_of_bit (valid_lamTr (by norm_num)) (by decide +kernel)

/-! ### Definition 9 check for the instance used: M_14(13, 10) is T_14 after two moves,
an undominated path on 14 − 13 = 1 vertex on the left side (the top square), then an undominated
path on 14 − 1 − 10 = 3 vertices on the right side (the right-edge squares of rows 1, 2, 3). -/

/-- the top square of T_14 -/
def top14 : Sq 14 := Sq.mk 0 0 (by norm_num)
/-- T_14 after the first move: the top square removed -/
def L14 : Finset (Sq 14) := T 14 \ {top14}
/-- the right-edge squares of rows 1, 2, 3 (no square to their right) -/
def right123 : Finset (Sq 14) :=
  {Sq.mk 1 0 (by norm_num), Sq.mk 2 0 (by norm_num), Sq.mk 3 0 (by norm_num)}

theorem M_14_13_10_two_moves :
    Move SitsOn (T 14) L14 ∧ Move SitsOn L14 (M 14 13 10) ∧ L14 \ M 14 13 10 = right123 := by
  have hL : L14 = pos 14 (rowUpd lamT 0 1) := by
    ext s
    have := s.idx_le
    rw [mem_pos]
    simp only [L14, T, top14, rowUpd, lamT, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_singleton, true_and]
    constructor
    · intro h; split_ifs with h0
      · by_contra hc; exact h (Sq.ext_ab (by simpa using h0) (by simp; omega))
      · omega
    · intro h he; subst he; simp at h
  have hR : M 14 13 10 = pos 14 (colUpd (rowUpd lamT 0 1) 1 3) := by
    rw [← pos_lamM (by norm_num)]
    congr 1; funext a
    simp only [lamM, colUpd, rowUpd, lamT]
    by_cases h1 : a = 0
    · subst h1; simp
    · by_cases h2 : a ≤ 3
      · simp [h1, h2]; omega
      · simp [h1, h2]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hL, ← pos_lamT]
    exact move_row ⟨by simp [lamT], by norm_num, Or.inl rfl⟩
  · rw [hL, hR]
    exact move_col ⟨by norm_num, fun j h1 h2 => by simp [rowUpd, lamT]; omega,
      by simp [rowUpd, lamT], Or.inr (by simp [rowUpd, lamT])⟩
  · rw [hR, hL]
    have key : ∀ x y : ℕ, (rowUpd lamT 0 1 x ≤ y ∧ ¬ colUpd (rowUpd lamT 0 1) 1 3 x ≤ y) ↔
        (1 ≤ x ∧ x ≤ 3 ∧ y = 0) := by
      intro x y
      simp only [colUpd, rowUpd, lamT]
      by_cases h1 : x = 0
      · subst h1; simp; omega
      · by_cases h2 : x ≤ 3
        · have h3 : 1 ≤ x ∧ x < 1 + 3 := by omega
          simp [h1, h3] <;> omega
        · have h3 : ¬ (1 ≤ x ∧ x < 1 + 3) := by omega
          simp [h1, h3] <;> omega
    ext s
    rw [Finset.mem_sdiff, mem_pos, mem_pos, key]
    simp only [right123, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, hb⟩
      rcases (show s.a = 1 ∨ s.a = 2 ∨ s.a = 3 by omega) with h1 | h1 | h1
      · exact Or.inl (Sq.ext_ab (by simp [h1]) (by simp [hb]))
      · exact Or.inr (Or.inl (Sq.ext_ab (by simp [h1]) (by simp [hb])))
      · exact Or.inr (Or.inr (Sq.ext_ab (by simp [h1]) (by simp [hb])))
    · rintro (rfl | rfl | rfl) <;> simp

/-! ### The conjectures -/

/-- **Conjecture 3** of the paper: "Let n ⩾ 2 be an even integer and 0 ⩽ k ⩽ n − 1 be an integer.
Then, Gr(M_n(n − 1, k)) = k − 1 if k is odd, and Gr(M_n(n − 1, k)) = k + 1 if k is even." -/
def Conjecture3 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → Even n → k ≤ n - 1 →
    Gr (M n (n - 1) k) = if Odd k then k - 1 else k + 1

/-- **Conjecture 3 is false**: Gr(M_14(13, 10)) = 15, not 11. -/
theorem not_conjecture3 : ¬ Conjecture3 := by
  intro h
  have := h 14 10 (by norm_num) (by decide) (by norm_num)
  rw [Gr_M_14_13_10] at this
  simp [Nat.odd_iff] at this

/-- The four failures of Conjecture 3 at n = 14 (k = 10, 11, 12, 13). -/
theorem conjecture3_fails_14 :
    Gr (M 14 13 10) ≠ 11 ∧ Gr (M 14 13 11) ≠ 10 ∧ Gr (M 14 13 12) ≠ 13 ∧ Gr (M 14 13 13) ≠ 12 := by
  rw [Gr_M_14_13_10, Gr_M_14_13_11, Gr_M_14_13_12, Gr_M_14_13_13]; decide

/-- **Conjecture 1** of the paper: "Let n be a positive integer. If k is an integer such that
0 ⩽ 2k ⩽ n, then Gr(T_n^{n−2k}) = 0 if n is odd, and Gr(T_n^{n−2k}) = 2k if n is even. If k is
an integer such that 0 ⩽ 2k + 1 ⩽ n, then Gr(T_n^{n−2k−1}) = 1 if n is odd, and
Gr(T_n^{n−2k−1}) = 2k if n is even." -/
def Conjecture1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ k : ℕ, 2 * k ≤ n → Gr (Ttrunc n (n - 2 * k)) = if Odd n then 0 else 2 * k) ∧
    (∀ k : ℕ, 2 * k + 1 ≤ n → Gr (Ttrunc n (n - 2 * k - 1)) = if Odd n then 1 else 2 * k)

/-- **Conjecture 1 is false**: Gr(T_14^2) = 10, not 12 (n = 14, k = 6). -/
theorem not_conjecture1 : ¬ Conjecture1 := by
  intro h
  have := (h 14 (by norm_num)).1 6 (by norm_num)
  rw [show 14 - 2 * 6 = 2 by norm_num, Gr_T14_2] at this
  simp [Nat.odd_iff] at this

/-- The conclusion of **Theorem 6** of the paper (which assumes Conjectures 2 and 3):
"Gr(T_n) = 1 if n is odd, and Gr(T_n) = n if n is even." -/
def Theorem6Conclusion : Prop :=
  ∀ n : ℕ, 1 ≤ n → Gr (T n) = if Odd n then 1 else n

/-- **The conclusion of Theorem 6 is false** for n = 14: Gr(T_14) = 13, not 14 (and this
refutes Conjecture 1 at k = 7 as well: T_14^0 = T_14). -/
theorem not_theorem6Conclusion : ¬ Theorem6Conclusion := by
  intro h
  have := h 14 (by norm_num)
  rw [Gr_T14] at this
  simp [Nat.odd_iff] at this

end PyrNim

#print axioms PyrNim.not_conjecture3
#print axioms PyrNim.not_conjecture1
#print axioms PyrNim.not_theorem6Conclusion
#print axioms PyrNim.Gr_T14
#print axioms PyrNim.Gr_M_14_13_10
#print axioms PyrNim.conjecture3_fails_14
#print axioms PyrNim.M_14_13_10_two_moves
#print axioms PyrNim.options_T14
#print axioms PyrNim.Gr_M_14_13_11
#print axioms PyrNim.Gr_M_14_13_12
#print axioms PyrNim.Gr_M_14_13_13
#print axioms PyrNim.Gr_T14_1
#print axioms PyrNim.Gr_T14_2
#print axioms PyrNim.Gr_pos_of_bit
