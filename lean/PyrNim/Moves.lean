/-
The moves of Pyramid Nim from a position `pos n lam` (T_n minus a Young diagram `lam`): they are
exactly the row moves and the column moves (`move_pos_iff`).  An undominated directed path never
turns: after a step down-left the next square's other upper neighbour would have to be removed
already, which forces a square that is still present to be removed, and symmetrically.
-/
import PyrNim.Pyramid

namespace PyrNim

open Finset

variable {n : ℕ}

theorem mem_pos {lam : ℕ → ℕ} {s : Sq n} : s ∈ pos n lam ↔ lam s.a ≤ s.b := by
  simp [pos]

theorem pos_sdiff_row {lam : ℕ → ℕ} {a w : ℕ} {H : Finset (Sq n)} (hw : lam a ≤ w)
    (hH : ∀ x : Sq n, x ∈ H ↔ x.a = a ∧ lam a ≤ x.b ∧ x.b < w) :
    pos n lam \ H = pos n (rowUpd lam a w) := by
  ext s
  rw [mem_sdiff, mem_pos, mem_pos, hH]
  unfold rowUpd
  by_cases h : s.a = a
  · rw [if_pos h, h]; omega
  · rw [if_neg h]; tauto

theorem pos_sdiff_col {lam : ℕ → ℕ} {a len : ℕ} {H : Finset (Sq n)}
    (hH : ∀ x : Sq n, x ∈ H ↔ a ≤ x.a ∧ x.a < a + len ∧ x.b = lam a)
    (hc : ∀ j, a ≤ j → j < a + len → lam j = lam a) :
    pos n lam \ H = pos n (colUpd lam a len) := by
  ext s
  rw [mem_sdiff, mem_pos, mem_pos, hH]
  unfold colUpd
  by_cases h : a ≤ s.a ∧ s.a < a + len
  · rw [if_pos h, hc s.a h.1 h.2]; omega
  · rw [if_neg h]; tauto

/-- the square `(a, b)` if it exists, otherwise `d` (only used where it exists). -/
def cellD (d : Sq n) (a b : ℕ) : Sq n := if h : a + b < n then Sq.mk a b h else d

theorem cellD_eq (d : Sq n) {a b : ℕ} (h : a + b < n) : cellD d a b = Sq.mk a b h := dif_pos h

/-- A row move is a move. -/
theorem move_row {lam : ℕ → ℕ} {a w : ℕ} (h : RowOK n lam a w) :
    Move SitsOn (pos n lam) (pos n (rowUpd lam a w)) := by
  obtain ⟨h1, h2, h3⟩ := h
  set b0 := lam a with hb0
  have hd : a + b0 < n := by omega
  set f : ℕ → Sq n := fun j => cellD (Sq.mk a b0 hd) a (b0 + j) with hf
  have hbd : ∀ j, j < w - b0 → a + (b0 + j) < n := by intro j hj; omega
  have hfj : ∀ j (hj : j < w - b0), f j = Sq.mk a (b0 + j) (hbd j hj) := fun j hj => cellD_eq _ _
  set p := (List.range (w - b0)).map f with hp
  have hmem : ∀ x : Sq n, x ∈ p ↔ x.a = a ∧ b0 ≤ x.b ∧ x.b < w := by
    intro x
    simp only [hp, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [hfj j hj]; simp; omega
    · rintro ⟨ha, hb1, hb2⟩
      refine ⟨x.b - b0, by omega, ?_⟩
      rw [hfj _ (by omega)]
      apply Sq.ext_ab <;> simp [ha]; omega
  have hH : ∀ x : Sq n, x ∈ p.toFinset ↔ x.a = a ∧ lam a ≤ x.b ∧ x.b < w := by
    intro x; rw [List.mem_toFinset, hmem]
  refine ⟨p, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, (pos_sdiff_row (by omega) hH).symm⟩
  · simp [hp]; omega
  · apply List.Nodup.map_on _ List.nodup_range
    intro x hx y hy hxy
    simp only [List.mem_range] at hx hy
    have := congrArg Sq.b hxy
    rw [hfj x hx, hfj y hy] at this
    simp at this; exact this
  · intro v hv
    rw [hmem] at hv
    rw [mem_pos, hv.1]; exact hv.2.1
  · rw [hp, List.isChain_map, List.isChain_range]
    intro m hm
    rw [sitsOn_iff, hfj m (by omega), hfj (m.succ) (by omega)]
    left; simp; omega
  · intro x hx
    rw [hH] at hx
    rw [mem_pos, hx.1]; exact hx.2.1
  · intro x hx y hy hyH hyx
    rw [hH] at hx hyH
    rw [mem_pos] at hy
    rcases (sitsOn_iff y x).1 hyx with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [← e1, hx.1] at hy; rw [← e1, hx.1] at hyH; omega
    · rcases h3 with h3 | h3
      · omega
      · have : y.a = a - 1 := by omega
        rw [this] at hy; omega

/-- A column move is a move. -/
theorem move_col {lam : ℕ → ℕ} {a len : ℕ} (h : ColOK n lam a len) :
    Move SitsOn (pos n lam) (pos n (colUpd lam a len)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  set b0 := lam a with hb0
  have hd : a + b0 < n := by omega
  set f : ℕ → Sq n := fun j => cellD (Sq.mk a b0 hd) (a + j) b0 with hf
  have hbd : ∀ j, j < len → a + j + b0 < n := by intro j hj; omega
  have hfj : ∀ j (hj : j < len), f j = Sq.mk (a + j) b0 (hbd j hj) := fun j hj => cellD_eq _ _
  set p := (List.range len).map f with hp
  have hmem : ∀ x : Sq n, x ∈ p ↔ a ≤ x.a ∧ x.a < a + len ∧ x.b = b0 := by
    intro x
    simp only [hp, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [hfj j hj]; simp; omega
    · rintro ⟨ha1, ha2, hb⟩
      refine ⟨x.a - a, by omega, ?_⟩
      rw [hfj _ (by omega)]
      apply Sq.ext_ab <;> simp [hb]; omega
  have hH : ∀ x : Sq n, x ∈ p.toFinset ↔ a ≤ x.a ∧ x.a < a + len ∧ x.b = lam a := by
    intro x; rw [List.mem_toFinset, hmem]
  refine ⟨p, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, (pos_sdiff_col hH h2).symm⟩
  · simp [hp]; omega
  · apply List.Nodup.map_on _ List.nodup_range
    intro x hx y hy hxy
    simp only [List.mem_range] at hx hy
    have := congrArg Sq.a hxy
    rw [hfj x hx, hfj y hy] at this
    simp at this; exact this
  · intro v hv
    rw [hmem] at hv
    rw [mem_pos, h2 v.a hv.1 hv.2.1, hv.2.2]
  · rw [hp, List.isChain_map, List.isChain_range]
    intro m hm
    rw [sitsOn_iff, hfj m (by omega), hfj (m.succ) (by omega)]
    right; simp; omega
  · intro x hx
    rw [hH] at hx
    rw [mem_pos, h2 x.a hx.1 hx.2.1, hx.2.2]
  · intro x hx y hy hyH hyx
    rw [hH] at hx hyH
    rw [mem_pos] at hy
    rcases (sitsOn_iff y x).1 hyx with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · -- y is directly up-left... y = (x.a, x.b - 1)
      have := h2 x.a hx.1 hx.2.1
      rw [← e1, this] at hy; omega
    · -- y = (x.a - 1, x.b)
      by_cases hxa : x.a = a
      · rcases h4 with h4 | h4
        · omega
        · have : y.a = a - 1 := by omega
          rw [this] at hy; omega
      · exact hyH ⟨by omega, by omega, by omega⟩

/-- Every move from `pos n lam` is a row move or a column move. -/
theorem move_cases {lam : ℕ → ℕ} (hv : Valid n lam) {S' : Finset (Sq n)}
    (h : Move SitsOn (pos n lam) S') :
    (∃ a w, RowOK n lam a w ∧ S' = pos n (rowUpd lam a w)) ∨
    (∃ a len, ColOK n lam a len ∧ S' = pos n (colUpd lam a len)) := by
  obtain ⟨p, ⟨hne, hnd, hS, hch⟩, ⟨-, hund⟩, rfl⟩ := h
  rw [List.isChain_iff_getElem] at hch
  have hL : 0 < p.length := List.length_pos_iff_ne_nil.2 hne
  have hpos : ∀ x ∈ p, lam x.a ≤ x.b := fun x hx => mem_pos.1 (hS x hx)
  have hdom : ∀ x ∈ p, ∀ y : Sq n, SitsOn y x → y ∉ p → y.b < lam y.a := by
    intro x hx y hyx hyp
    by_contra hc
    exact hund x (List.mem_toFinset.2 hx) y (mem_pos.2 (by omega))
      (fun h => hyp (List.mem_toFinset.1 h)) hyx
  have hstep : ∀ i (hi : i + 1 < p.length),
      ((p[i+1]).a = (p[i]).a ∧ (p[i+1]).b = (p[i]).b + 1) ∨
      ((p[i+1]).a = (p[i]).a + 1 ∧ (p[i+1]).b = (p[i]).b) :=
    fun i hi => (sitsOn_iff _ _).1 (hch i hi)
  have hrow : ∀ i (hi : i < p.length), (p[i]).a + (p[i]).b = (p[0]).a + (p[0]).b + i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have := ih (by omega)
      rcases hstep i hi with h | h <;> omega
  have huniq : ∀ y ∈ p, ∀ i (hi : i < p.length), y.a + y.b = (p[i]).a + (p[i]).b → y = p[i] := by
    intro y hy i hi he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
    have h1 := hrow i hi
    have h2 := hrow j hj
    have : j = i := by omega
    subst this; rfl
  -- an undominated directed path does not turn
  have hturn : ∀ i (hi : i + 2 < p.length), ((p[i+1]).a = (p[i]).a ↔ (p[i+2]).a = (p[i+1]).a) := by
    intro i hi
    have pi := hpos _ (List.getElem_mem (show i < p.length by omega))
    have s2 := hstep (i+1) hi
    have e2 : p[i+1+1] = p[i+2] := rfl
    rw [e2] at s2
    rcases hstep i (by omega) with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases s2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · omega
    · -- down-right then down-left: the square (a+1, b) is still present and dominates
      exfalso
      have hy : (p[i]).a + 1 + (p[i]).b < n := by have := (p[i+2]).a_add_b_lt; omega
      have hyx : SitsOn (Sq.mk _ _ hy) p[i+2] := (sitsOn_iff _ _).2 (Or.inl ⟨by simp; omega, by simp; omega⟩)
      have hyp : Sq.mk _ _ hy ∉ p := by
        intro hy'
        have := congrArg Sq.a (huniq _ hy' (i+1) (by omega) (by simp; omega))
        simp at this; omega
      have := hdom _ (List.getElem_mem hi) _ hyx hyp
      simp at this
      have := hv.anti (p[i]).a
      omega
    · exfalso
      have hy : (p[i]).a + ((p[i]).b + 1) < n := by have := (p[i+2]).a_add_b_lt; omega
      have hyx : SitsOn (Sq.mk _ _ hy) p[i+2] := (sitsOn_iff _ _).2 (Or.inr ⟨by simp; omega, by simp; omega⟩)
      have hyp : Sq.mk _ _ hy ∉ p := by
        intro hy'
        have := congrArg Sq.a (huniq _ hy' (i+1) (by omega) (by simp; omega))
        simp at this; omega
      have := hdom _ (List.getElem_mem hi) _ hyx hyp
      simp at this
      omega
    · omega
  have hall : ∀ i (hi : i + 1 < p.length) (h1 : 1 < p.length),
      ((p[i+1]).a = (p[i]).a ↔ (p[1]).a = (p[0]).a) := by
    intro i
    induction i with
    | zero => intro _ _; simp
    | succ i ih =>
      intro hi h1
      rw [← ih (by omega) h1, hturn i hi]
  obtain ⟨a0, ha0⟩ : ∃ x, (p[0]).a = x := ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ x, (p[0]).b = x := ⟨_, rfl⟩
  have hp0 : p[0] ∈ p := List.getElem_mem hL
  -- the first square: lam a0 = b0
  have hfirst : lam a0 = b0 := by
    have := hpos _ hp0
    rw [ha0, hb0] at this
    rcases Nat.eq_zero_or_pos b0 with hb | hb
    · omega
    · have hy : a0 + (b0 - 1) < n := by have := (p[0]).a_add_b_lt; omega
      have hyx : SitsOn (Sq.mk _ _ hy) p[0] :=
        (sitsOn_iff _ _).2 (Or.inl ⟨by simp [ha0], by simp [hb0]; omega⟩)
      have hyp : Sq.mk _ _ hy ∉ p := by
        intro hy'
        obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 hy'
        have := hrow j hj; rw [he] at this; simp at this; omega
      have := hdom _ hp0 _ hyx hyp
      simp at this; omega
  have hup : a0 = 0 ∨ b0 < lam (a0 - 1) := by
    rcases Nat.eq_zero_or_pos a0 with ha | ha
    · exact Or.inl ha
    · right
      have hy : (a0 - 1) + b0 < n := by have := (p[0]).a_add_b_lt; omega
      have hyx : SitsOn (Sq.mk _ _ hy) p[0] :=
        (sitsOn_iff _ _).2 (Or.inr ⟨by simp [ha0]; omega, by simp [hb0]⟩)
      have hyp : Sq.mk _ _ hy ∉ p := by
        intro hy'
        obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 hy'
        have := hrow j hj; rw [he] at this; simp at this; omega
      have := hdom _ hp0 _ hyx hyp
      simpa using this
  by_cases hdir : p.length = 1 ∨ (∃ h1 : 1 < p.length, (p[1]).a = (p[0]).a)
  · -- a straight run inside the line of squares with a0 squares to their left: a row move
    have hc : ∀ i (hi : i < p.length), (p[i]).a = a0 ∧ (p[i]).b = b0 + i := by
      intro i
      induction i with
      | zero => intro _; simp [ha0, hb0]
      | succ i ih =>
        intro hi
        have := ih (by omega)
        have hs : (p[i+1]).a = (p[i]).a := by
          rcases hdir with hd | ⟨h1, hd⟩
          · omega
          · exact (hall i hi h1).2 hd
        rcases hstep i hi with h | h <;> omega
    have hmem : ∀ x : Sq n, x ∈ p ↔ x.a = a0 ∧ b0 ≤ x.b ∧ x.b < b0 + p.length := by
      intro x
      constructor
      · intro hx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
        have := hc j hj; omega
      · rintro ⟨h1, h2, h3⟩
        have := hc (x.b - b0) (by omega)
        have : x = p[x.b - b0] := Sq.ext_ab (by omega) (by omega)
        rw [this]; exact List.getElem_mem _
    have hlast := hc (p.length - 1) (by omega)
    have hlastlt := (p[p.length-1]).a_add_b_lt
    have hok : RowOK n lam a0 (b0 + p.length) := by
      refine ⟨by omega, by omega, ?_⟩
      rcases Nat.eq_zero_or_pos a0 with ha | ha
      · exact Or.inl ha
      · right
        have hy : (a0 - 1) + (b0 + (p.length - 1)) < n := by omega
        have hyx : SitsOn (Sq.mk _ _ hy) p[p.length-1] :=
          (sitsOn_iff _ _).2 (Or.inr ⟨by simp; omega, by simp; omega⟩)
        have hyp : Sq.mk _ _ hy ∉ p := by
          rw [hmem]; simp; omega
        have := hdom _ (List.getElem_mem _) _ hyx hyp
        simp at this; omega
    left
    refine ⟨a0, b0 + p.length, hok, (pos_sdiff_row (by omega) ?_)⟩
    intro x; rw [List.mem_toFinset, hmem, hfirst]
  · -- a straight run down a line of squares with b0 squares to their right: a column move
    have h1 : 1 < p.length := by omega
    have hd0 : (p[1]).a = (p[0]).a + 1 := by
      rcases hstep 0 h1 with h | h
      · exact absurd ⟨h1, h.1⟩ (fun hh => hdir (Or.inr hh))
      · exact h.1
    have hc : ∀ i (hi : i < p.length), (p[i]).a = a0 + i ∧ (p[i]).b = b0 := by
      intro i
      induction i with
      | zero => intro _; simp [ha0, hb0]
      | succ i ih =>
        intro hi
        have := ih (by omega)
        have hs : (p[i+1]).a ≠ (p[i]).a := by
          intro hs
          have := (hall i hi h1).1 hs
          omega
        rcases hstep i hi with h | h <;> omega
    have hmem : ∀ x : Sq n, x ∈ p ↔ a0 ≤ x.a ∧ x.a < a0 + p.length ∧ x.b = b0 := by
      intro x
      constructor
      · intro hx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
        have := hc j hj; omega
      · rintro ⟨h1, h2, h3⟩
        have := hc (x.a - a0) (by omega)
        have : x = p[x.a - a0] := Sq.ext_ab (by omega) (by omega)
        rw [this]; exact List.getElem_mem _
    have hlast := hc (p.length - 1) (by omega)
    have hlastlt := (p[p.length-1]).a_add_b_lt
    have hcol : ∀ j, a0 ≤ j → j < a0 + p.length → lam j = lam a0 := by
      intro j hj1 hj2
      have hcj := hc (j - a0) (by omega)
      have hpj := hpos _ (List.getElem_mem (show j - a0 < p.length by omega))
      rw [hcj.1, hcj.2, show a0 + (j - a0) = j by omega] at hpj
      rw [hfirst]
      rcases Nat.eq_zero_or_pos b0 with hb | hb
      · omega
      · have hy : j + (b0 - 1) < n := by have := (p[j - a0]).a_add_b_lt; omega
        have hyx : SitsOn (Sq.mk _ _ hy) p[j - a0] :=
          (sitsOn_iff _ _).2 (Or.inl ⟨by simp; omega, by simp; omega⟩)
        have hyp : Sq.mk _ _ hy ∉ p := by
          rw [hmem]; simp; omega
        have := hdom _ (List.getElem_mem _) _ hyx hyp
        simp at this; omega
    have hok : ColOK n lam a0 p.length := ⟨by omega, hcol, by omega, by rw [hfirst]; exact hup⟩
    right
    refine ⟨a0, p.length, hok, (pos_sdiff_col ?_ hcol)⟩
    intro x; rw [List.mem_toFinset, hmem, hfirst]

/-- The moves from T_n minus a Young diagram are exactly the row moves and the column moves. -/
theorem move_pos_iff {lam : ℕ → ℕ} (hv : Valid n lam) (S' : Finset (Sq n)) :
    Move SitsOn (pos n lam) S' ↔
      (∃ a w, RowOK n lam a w ∧ S' = pos n (rowUpd lam a w)) ∨
      (∃ a len, ColOK n lam a len ∧ S' = pos n (colUpd lam a len)) := by
  constructor
  · exact move_cases hv
  · rintro (⟨a, w, h, rfl⟩ | ⟨a, len, h, rfl⟩)
    · exact move_row h
    · exact move_col h

end PyrNim
