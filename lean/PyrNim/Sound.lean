/-
Soundness of the efficient checker: if the bit-parallel checks of `PyrNim/Code.lean` succeed
(they are run by the kernel in `PyrNim/CheckNN.lean`), then for every position `pos 14 lam`
reachable from T_14 and every `v`, if bit `rank lam` of `bv v` is set then the (honest) Grundy
value of `pos 14 lam` is `v`.
-/
import PyrNim.Moves
import PyrNim.Code

namespace PyrNim.Code

open PyrNim

/-! ### The rank table -/

theorem bv_ge : ∀ v, 20 ≤ v → bv v = 0 := by
  intro v hv
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 20 := ⟨v - 20, by omega⟩
  rfl

theorem sz_rec : ∀ a < 13, ∀ y ≤ 14 - a, sz a y = P (a + 1) (min y (13 - a) + 1) := by decide
theorem sz_last : ∀ y ≤ 1, sz 13 y = 1 := by decide
theorem P_mono : ∀ a < 14, ∀ y ≤ 15, ∀ z ≤ 15, y ≤ z → z ≤ 15 - a → P a y ≤ P a z := by decide
theorem P_step : ∀ a < 14, ∀ y ≤ 14 - a, P a y < P a (y + 1) := by decide
theorem NN_eq : NN = 9694845 := by decide
theorem allMK_length : allMK.length = 1120 := by decide +kernel

theorem P_add_sz {a y : ℕ} (ha : a < 14) (hy : y ≤ 14 - a) : P a y + sz a y = P a (y + 1) := by
  have := P_step a ha y hy
  unfold sz; omega

/-- strict monotonicity of `P a` on `0 .. 15 - a` -/
theorem P_lt {a y z : ℕ} (ha : a < 14) (hyz : y < z) (hz : z ≤ 15 - a) : P a y < P a z := by
  have h1 := P_step a ha y (by omega)
  have h2 := P_mono a ha (y + 1) (by omega) z (by omega) (by omega) hz
  omega

/-! ### Ranks -/

/-- `rankAux lam f j = Σ_{i = j}^{j+f-1} P i (lam i)` -/
def rankAux (lam : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, j => P j (lam j) + rankAux lam f (j + 1)

/-- rank of the tail `(lam j, …, lam 13)` -/
def rankFrom (lam : ℕ → ℕ) (j : ℕ) : ℕ := rankAux lam (14 - j) j

/-- the lexicographic rank of the Young diagram `lam`: the index of `pos 14 lam` in the bitmaps -/
def rank (lam : ℕ → ℕ) : ℕ := rankFrom lam 0

theorem rankFrom_succ (lam : ℕ → ℕ) {j : ℕ} (hj : j < 14) :
    rankFrom lam j = P j (lam j) + rankFrom lam (j + 1) := by
  unfold rankFrom
  rw [show 14 - j = (14 - (j + 1)) + 1 by omega]
  rfl

theorem rankFrom_14 (lam : ℕ → ℕ) : rankFrom lam 14 = 0 := rfl

theorem _root_.PyrNim.Valid.le14 {lam : ℕ → ℕ} (hv : Valid 14 lam) (j : ℕ) : lam j ≤ 14 - j := by
  exact hv.bound j

theorem rank_tail_lt {lam : ℕ → ℕ} (hv : Valid 14 lam) :
    ∀ j < 14, rankFrom lam (j + 1) < sz j (lam j) := by
  intro j hj
  induction h : 13 - j generalizing j with
  | zero =>
    have : j = 13 := by omega
    subst this
    rw [rankFrom_14, sz_last _ (hv.le14 13)]; omega
  | succ k ih =>
    have ih' := ih (j + 1) (by omega) (by omega)
    rw [rankFrom_succ lam (show j + 1 < 14 by omega)]
    have h1 := hv.le14 (j + 1)
    have h2 := hv.anti j
    have h3 := hv.le14 j
    rw [sz_rec j (by omega) (lam j) h3]
    have h4 := P_add_sz (show j + 1 < 14 by omega) h1
    have h5 := P_mono (j + 1) (by omega) (lam (j + 1) + 1) (by omega) (min (lam j) (13 - j) + 1)
      (by omega) (by omega) (by omega)
    omega

theorem rank_lt {lam : ℕ → ℕ} (hv : Valid 14 lam) : rank lam < NN := by
  have h1 := rank_tail_lt hv 0 (by omega)
  have h2 := P_add_sz (a := 0) (y := lam 0) (by omega) (hv.le14 0)
  have h3 := P_mono 0 (by omega) (lam 0 + 1) (by have := hv.le14 0; omega) 15 (by omega)
    (by have := hv.le14 0; omega) (by omega)
  unfold rank NN
  rw [rankFrom_succ lam (by omega)]
  omega

/-- the rank of a tail lies in the block of its first entry -/
theorem rankFrom_mem {lam : ℕ → ℕ} (hv : Valid 14 lam) {j : ℕ} (hj : j < 14) :
    P j (lam j) ≤ rankFrom lam j ∧ rankFrom lam j < P j (lam j + 1) := by
  have h1 := rank_tail_lt hv j hj
  have h2 := P_add_sz hj (hv.le14 j)
  rw [rankFrom_succ lam hj]
  omega

/-! ### Bit lemmas -/

theorem testBit_ival (lo hi i : ℕ) : (ival lo hi).testBit i = true ↔ lo ≤ i ∧ i < hi := by
  unfold ival
  by_cases h : lo ≤ hi
  · have : 2 ^ hi - 2 ^ lo = (2 ^ (hi - lo) - 1) <<< lo := by
      rw [Nat.shiftLeft_eq, Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel h]
    rw [this, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · have : 2 ^ hi - 2 ^ lo = 0 := by
      apply Nat.sub_eq_zero_of_le
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [this, Nat.zero_testBit]
    simp only [Bool.false_eq_true, false_iff, not_and, not_lt]
    omega

theorem testBit_ALL (i : ℕ) : ALL.testBit i = true ↔ i < NN := by
  unfold ALL; rw [Nat.testBit_two_pow_sub_one]; simp

theorem testBit_liftAux (a m i : ℕ) : ∀ k, (liftAux a m k).testBit i = true ↔
    ∃ y < k, P a y ≤ i ∧ i - P a y < sz a y ∧ m.testBit (i - P a y) = true := by
  intro k
  induction k with
  | zero => simp [liftAux]
  | succ k ih =>
    rw [liftAux, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, Nat.testBit_land,
      Nat.testBit_two_pow_sub_one]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨y, by omega, h⟩
      · exact ⟨k, by omega, h1, h3, h2⟩
    · rintro ⟨y, hy, h⟩
      by_cases hyk : y < k
      · exact Or.inl ⟨y, hyk, h⟩
      · have : y = k := by omega
        subst this
        exact Or.inr ⟨h.1, h.2.2, h.2.1⟩

theorem testBit_lift {lam : ℕ → ℕ} (hv : Valid 14 lam) {j : ℕ} (hj : j < 14) (m : ℕ) :
    (lift j m).testBit (rankFrom lam j) = m.testBit (rankFrom lam (j + 1)) := by
  have hmem := rankFrom_mem hv hj
  have hrs := rankFrom_succ lam hj
  have hl := hv.le14 j
  apply Bool.eq_iff_iff.2
  unfold lift
  rw [testBit_liftAux]
  constructor
  · rintro ⟨y, hy, h1, h2, h3⟩
    have h4 := P_add_sz hj (show y ≤ 14 - j by omega)
    have hy' : y = lam j := by
      rcases lt_trichotomy y (lam j) with h | h | h
      · have := P_mono j hj (y + 1) (by omega) (lam j) (by omega) (by omega) (by omega); omega
      · exact h
      · have := P_mono j hj (lam j + 1) (by omega) y (by omega) (by omega) (by omega); omega
    subst hy'
    rwa [show rankFrom lam j - P j (lam j) = rankFrom lam (j + 1) by omega] at h3
  · intro h
    refine ⟨lam j, by omega, hmem.1, ?_, ?_⟩
    · have := rank_tail_lt hv j hj; omega
    · rwa [show rankFrom lam j - P j (lam j) = rankFrom lam (j + 1) by omega]

theorem testBit_liftFrom {lam : ℕ → ℕ} (hv : Valid 14 lam) :
    ∀ k a, k ≤ a → a ≤ 14 → ∀ m,
      (liftFrom k a m).testBit (rankFrom lam (a - k)) = m.testBit (rankFrom lam a) := by
  intro k
  induction k with
  | zero => intro a _ _ m; rfl
  | succ k ih =>
    intro a hka ha m
    rw [liftFrom, show a - (k + 1) = (a - 1) - k by omega, ih (a - 1) (by omega) (by omega),
      testBit_lift hv (by omega), show a - 1 + 1 = a by omega]

theorem testBit_eqMask {lam : ℕ → ℕ} (hv : Valid 14 lam) {a x : ℕ} (ha : a < 14)
    (hx : x ≤ 14 - a) : (eqMask a x).testBit (rank lam) = true ↔ lam a = x := by
  unfold eqMask rank
  have := testBit_liftFrom hv a a le_rfl (by omega) (ival (P a x) (P a (x + 1)))
  rw [Nat.sub_self] at this
  rw [this, testBit_ival]
  have hmem := rankFrom_mem hv ha
  have hl := hv.le14 a
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy x (lam a) with h | h | h
    · have := P_mono a ha (x + 1) (by omega) (lam a) (by omega) (by omega) (by omega); omega
    · exact h.symm
    · have := P_mono a ha (lam a + 1) (by omega) x (by omega) (by omega) (by omega); omega
  · rintro rfl; exact hmem

theorem testBit_geMask {lam : ℕ → ℕ} (hv : Valid 14 lam) {a w : ℕ} (ha : a < 14)
    (hw : w ≤ 15 - a) : (geMask a w).testBit (rank lam) = true ↔ w ≤ lam a := by
  unfold geMask rank
  have := testBit_liftFrom hv a a le_rfl (by omega) (ival (P a w) (P a (15 - a)))
  rw [Nat.sub_self] at this
  rw [this, testBit_ival]
  have hmem := rankFrom_mem hv ha
  have hl := hv.le14 a
  have h15 := P_mono a ha (lam a + 1) (by omega) (15 - a) (by omega) (by omega) le_rfl
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hc
    have := P_mono a ha (lam a + 1) (by omega) w (by omega) (by omega) (by omega); omega
  · intro h
    have := P_mono a ha w (by omega) (lam a) (by omega) h (by omega)
    omega

theorem testBit_colEq {lam : ℕ → ℕ} (hv : Valid 14 lam) {a b : ℕ} :
    ∀ len, a + len + b ≤ 14 → ((colEq a b len).testBit (rank lam) = true ↔
      ∀ j, a ≤ j → j < a + len → lam j = b) := by
  intro len
  induction len with
  | zero =>
    intro _
    rw [colEq, testBit_ALL]
    simp only [rank_lt hv, true_iff]
    intro j h1 h2; omega
  | succ len ih =>
    intro h
    rw [colEq, Nat.testBit_land, Bool.and_eq_true, ih (by omega),
      testBit_eqMask hv (by omega) (by omega)]
    constructor
    · rintro ⟨h1, h2⟩ j hj1 hj2
      by_cases hj : j < a + len
      · exact h1 j hj1 hj
      · rw [show j = a + len by omega]; exact h2
    · intro h1
      exact ⟨fun j hj1 hj2 => h1 j hj1 (by omega), h1 _ (by omega) (by omega)⟩

theorem testBit_upMask {lam : ℕ → ℕ} (hv : Valid 14 lam) {a w : ℕ} (ha : a < 14)
    (hw : w ≤ 15 - a) : (upMask a w).testBit (rank lam) = true ↔ (a = 0 ∨ w ≤ lam (a - 1)) := by
  unfold upMask
  split_ifs with h
  · rw [testBit_ALL]; simp [h, rank_lt hv]
  · rw [testBit_geMask hv (by omega) (by omega)]; simp [h]

/-! ### Move kinds -/

/-- when the move kind `t` applies to `lam` -/
def Applies (lam : ℕ → ℕ) : MK → Prop
  | .row a x w => lam a = x ∧ RowOK 14 lam a w
  | .col a b len => lam a = b ∧ ColOK 14 lam a len

theorem mem_allMK_row {a x w : ℕ} : MK.row a x w ∈ allMK ↔ a < 14 ∧ x < 15 - a ∧ w < 15 - a ∧ x < w := by
  simp [allMK]

theorem mem_allMK_col {a b len : ℕ} :
    MK.col a b len ∈ allMK ↔ a < 14 ∧ b < 14 - a ∧ len < 15 - a ∧ 1 ≤ len ∧ a + len + b ≤ 14 := by
  simp [allMK]

theorem testBit_mask {lam : ℕ → ℕ} (hv : Valid 14 lam) {t : MK} (ht : t ∈ allMK) :
    (mask t).testBit (rank lam) = true ↔ Applies lam t := by
  cases t with
  | row a x w =>
    obtain ⟨h1, h2, h3, h4⟩ := mem_allMK_row.1 ht
    rw [mask, Nat.testBit_land, Bool.and_eq_true, testBit_eqMask hv h1 (by omega),
      testBit_upMask hv h1 (by omega)]
    simp only [Applies, RowOK]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨rfl, h4, by omega, h⟩
    · rintro ⟨rfl, -, -, h⟩; exact ⟨rfl, h⟩
  | col a b len =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_allMK_col.1 ht
    rw [mask, Nat.testBit_land, Bool.and_eq_true, testBit_colEq hv len h5,
      testBit_upMask hv h1 (by omega)]
    simp only [Applies, ColOK]
    constructor
    · rintro ⟨hc, hu⟩
      have hb : lam a = b := hc a le_rfl (by omega)
      refine ⟨hb, h4, fun j hj1 hj2 => by rw [hc j hj1 hj2, hb], by omega, ?_⟩
      rcases hu with hu | hu
      · exact Or.inl hu
      · right; omega
    · rintro ⟨rfl, -, hc, -, hu⟩
      refine ⟨hc, ?_⟩
      rcases hu with hu | hu
      · exact Or.inl hu
      · right; omega

theorem row_mem_allMK {lam : ℕ → ℕ} {a w : ℕ} (h : RowOK 14 lam a w) :
    MK.row a (lam a) w ∈ allMK := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [mem_allMK_row]; omega

theorem col_mem_allMK {lam : ℕ → ℕ} {a len : ℕ} (h : ColOK 14 lam a len) :
    MK.col a (lam a) len ∈ allMK := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [mem_allMK_col]; omega

/-! ### Rank of an option -/

theorem rankAux_update_out (lam : ℕ → ℕ) (c y : ℕ) :
    ∀ g k, c < k → rankAux (fun i => if i = c then y else lam i) g k = rankAux lam g k := by
  intro g
  induction g with
  | zero => intro k _; rfl
  | succ g ihg =>
    intro k hk
    simp only [rankAux, if_neg (show ¬ k = c by omega), ihg (k + 1) (by omega)]

theorem rankAux_update (lam : ℕ → ℕ) (c y : ℕ) :
    ∀ f j, j ≤ c → c < j + f →
      rankAux (fun i => if i = c then y else lam i) f j + P c (lam c) = rankAux lam f j + P c y := by
  intro f
  induction f with
  | zero => intro j h1 h2; omega
  | succ f ih =>
    intro j h1 h2
    simp only [rankAux]
    by_cases hj : j = c
    · rw [if_pos hj, rankAux_update_out lam c y f (j + 1) (by omega), hj]; omega
    · rw [if_neg hj]
      have := ih (j + 1) (by omega) (by omega)
      omega

theorem rank_update (lam : ℕ → ℕ) {c : ℕ} (hc : c < 14) (y : ℕ) :
    rank (fun i => if i = c then y else lam i) + P c (lam c) = rank lam + P c y :=
  rankAux_update lam c y 14 0 (by omega) (by omega)

theorem rank_rowUpd {lam : ℕ → ℕ} (_hv : Valid 14 lam) {a w : ℕ} (h : RowOK 14 lam a w) :
    rank (rowUpd lam a w) = rank lam + delta (.row a (lam a) w) := by
  obtain ⟨h1, h2, h3⟩ := h
  have := rank_update lam (show a < 14 by omega) w
  have hm := P_mono a (by omega) (lam a) (by omega) w (by omega) (by omega) (by omega)
  simp only [delta]
  unfold rowUpd
  omega

theorem rank_colUpd {lam : ℕ → ℕ} (_hv : Valid 14 lam) {a len : ℕ} (h : ColOK 14 lam a len) :
    rank (colUpd lam a len) = rank lam + delta (.col a (lam a) len) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [delta]
  have key : ∀ l, l ≤ len → rank (colUpd lam a l) = rank lam + colDelta a (lam a) l := by
    intro l
    induction l with
    | zero =>
      intro _
      have : colUpd lam a 0 = lam := by funext j; simp [colUpd]
      rw [this]; rfl
    | succ l ih =>
      intro hl
      have e : colUpd lam a (l + 1) =
          fun i => if i = a + l then lam a + 1 else colUpd lam a l i := by
        funext i
        unfold colUpd
        by_cases hi : i = a + l
        · subst hi; simp
        · rw [if_neg hi]
          by_cases h5 : a ≤ i ∧ i < a + l
          · rw [if_pos h5, if_pos (by omega)]
          · rw [if_neg h5, if_neg (by omega)]
      have hu := rank_update (colUpd lam a l) (show a + l < 14 by omega) (lam a + 1)
      have hcl : colUpd lam a l (a + l) = lam a := by
        unfold colUpd; rw [if_neg (by omega)]; exact h2 _ (by omega) (by omega)
      rw [hcl] at hu
      have hm := P_mono (a + l) (by omega) (lam a) (by omega) (lam a + 1) (by omega) (by omega)
        (by omega)
      rw [e, colDelta]
      have := ih (by omega)
      omega
  exact key len le_rfl

/-! ### The checks and the soundness theorem -/

theorem testBit_foldl_or {α : Type} (g : α → ℕ) (r : ℕ) :
    ∀ (l : List α) (acc : ℕ), (l.foldl (fun acc t => acc ||| g t) acc).testBit r = true ↔
      acc.testBit r = true ∨ ∃ t ∈ l, (g t).testBit r = true := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons t l ih =>
    intro acc
    rw [List.foldl_cons, ih, Nat.testBit_lor, Bool.or_eq_true]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

theorem testBit_optOf (B r : ℕ) : (optOf B).testBit r = true ↔
    ∃ t ∈ allMK, B.testBit (delta t + r) = true ∧ (mask t).testBit r = true := by
  unfold optOf
  rw [testBit_foldl_or]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, Nat.testBit_land,
    Nat.testBit_shiftRight, Bool.and_eq_true]

theorem testBit_above (v r : ℕ) : (above v).testBit r = true ↔
    ∃ u, v < u ∧ (bv u).testBit r = true := by
  unfold above
  rw [testBit_foldl_or]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range]
  constructor
  · rintro ⟨u, -, hu⟩
    split_ifs at hu with h
    · exact ⟨u, h, hu⟩
    · simp at hu
  · rintro ⟨u, hu, hb⟩
    by_cases h20 : u < 20
    · exact ⟨u, h20, by rw [if_pos hu]; exact hb⟩
    · rw [bv_ge u (by omega)] at hb; simp at hb

theorem testBit_allBits (r : ℕ) : allBits.testBit r = true ↔ ∃ u, (bv u).testBit r = true := by
  unfold allBits
  rw [testBit_foldl_or]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range]
  constructor
  · rintro ⟨u, -, hu⟩; exact ⟨u, hu⟩
  · rintro ⟨u, hb⟩
    by_cases h20 : u < 20
    · exact ⟨u, h20, hb⟩
    · rw [bv_ge u (by omega)] at hb; simp at hb

/-- What the kernel checks (in `PyrNim/CheckNN.lean`):
* every rank `< NN` lies in some bitmap;
* for each value `v`: no position of `bv v` has an option in `bv v`, and every position in a
  bitmap of a larger value has an option in `bv v`. -/
structure Checks : Prop where
  cover : (ALL &&& allBits) = ALL
  opt : ∀ v < 20, (bv v &&& optOf (bv v)) = 0 ∧ (above v &&& optOf (bv v)) = above v

/-- **Soundness.**  If the checks pass, then the bitmaps give the honest Grundy values of all
positions reachable from T_14. -/
theorem sound (hc : Checks) : ∀ (lam : ℕ → ℕ), Valid 14 lam → ∀ v,
    (bv v).testBit (rank lam) = true → Gr (pos 14 lam) = v := by
  intro lam
  induction hm : (pos 14 lam).card using Nat.strong_induction_on generalizing lam with
  | _ m ih =>
  intro hv v hb
  have hv20 : v < 20 := by
    by_contra h
    rw [bv_ge v (by omega)] at hb; simp at hb
  -- options of `pos 14 lam`, with their ranks
  have ihm : ∀ lam', Valid 14 lam' → Move SitsOn (pos 14 lam) (pos 14 lam') → ∀ u,
      (bv u).testBit (rank lam') = true → Gr (pos 14 lam') = u := by
    intro lam' hv' hmv u hu
    exact ih _ (hm ▸ hmv.card_lt) lam' rfl hv' u hu
  apply grundy_eq_of
  · -- every smaller value is the value of an option
    intro w hw
    have h1 : (above w).testBit (rank lam) = true := (testBit_above w _).2 ⟨v, hw, hb⟩
    have h2 := congrArg (fun x => x.testBit (rank lam)) ((hc.opt w (by omega)).2)
    simp only [Nat.testBit_land, h1, Bool.true_and] at h2
    obtain ⟨t, ht, htb, htm⟩ := (testBit_optOf _ _).1 h2
    have happ := (testBit_mask hv ht).1 htm
    cases t with
    | row a x w' =>
      obtain ⟨rfl, hok⟩ := happ
      have hmv := move_row hok
      refine ⟨_, hmv, ihm _ (hv.rowUpd hok) hmv w ?_⟩
      rw [rank_rowUpd hv hok, Nat.add_comm]; exact htb
    | col a b len =>
      obtain ⟨rfl, hok⟩ := happ
      have hmv := move_col hok
      refine ⟨_, hmv, ihm _ (hv.colUpd hok) hmv w ?_⟩
      rw [rank_colUpd hv hok, Nat.add_comm]; exact htb
  · -- no option has value v
    intro S' hS'
    have hmv := hS'
    rcases move_cases hv hS' with ⟨a, w, hok, rfl⟩ | ⟨a, len, hok, rfl⟩
    · have hv' := hv.rowUpd hok
      have hr := rank_lt hv'
      have hcov := congrArg (fun x => x.testBit (rank (rowUpd lam a w))) hc.cover
      simp only [Nat.testBit_land, (testBit_ALL _).2 hr, Bool.true_and] at hcov
      obtain ⟨u, hu⟩ := (testBit_allBits _).1 hcov
      rw [show grundy SitsOn (pos 14 (rowUpd lam a w)) = u from ihm _ hv' hmv u hu]
      rintro rfl
      have ht := row_mem_allMK hok
      have hmask := (testBit_mask hv ht).2 ⟨rfl, hok⟩
      have hopt := (testBit_optOf (bv u) (rank lam)).2
        ⟨_, ht, by rw [Nat.add_comm, ← rank_rowUpd hv hok]; exact hu, hmask⟩
      have h0 := congrArg (fun x => x.testBit (rank lam)) ((hc.opt u hv20).1)
      simp [hb, hopt] at h0
    · have hv' := hv.colUpd hok
      have hr := rank_lt hv'
      have hcov := congrArg (fun x => x.testBit (rank (colUpd lam a len))) hc.cover
      simp only [Nat.testBit_land, (testBit_ALL _).2 hr, Bool.true_and] at hcov
      obtain ⟨u, hu⟩ := (testBit_allBits _).1 hcov
      rw [show grundy SitsOn (pos 14 (colUpd lam a len)) = u from ihm _ hv' hmv u hu]
      rintro rfl
      have ht := col_mem_allMK hok
      have hmask := (testBit_mask hv ht).2 ⟨rfl, hok⟩
      have hopt := (testBit_optOf (bv u) (rank lam)).2
        ⟨_, ht, by rw [Nat.add_comm, ← rank_colUpd hv hok]; exact hu, hmask⟩
      have h0 := congrArg (fun x => x.testBit (rank lam)) ((hc.opt u hv20).1)
      simp [hb, hopt] at h0

end PyrNim.Code
