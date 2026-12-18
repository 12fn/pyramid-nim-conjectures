/-
Pyramid Nim on a digraph, following Section 2 of
  S. J. Curran, D. Gray, S. C. Locke, R. M. Low, "Pyramid Nim", INTEGERS 22 (2022), #G2.

  "Let D be a directed acyclic graph. [...] A subdigraph H of D is undominated if there are no
   pairs of vertices x and y with x in V(H) and y in V(D) − V(H) such that yx is an arc of D.
   Two players play Pyramid Nim on D by alternately removing the vertices of an undominated
   directed path P, where P has at least one vertex. A player loses when there is no move
   remaining."

A position is the digraph that is left, i.e. the subdigraph of the starting digraph induced on
the set `S` of vertices not yet removed; we represent it by `S`.  The arcs are given by a relation
`adj` (`adj y x` means that yx is an arc).
-/
import Mathlib

namespace PyrNim

open Finset

section Game

variable {V : Type*} [DecidableEq V] (adj : V → V → Prop)

/-- The vertex set `H` spans an undominated subdigraph of the digraph induced on `S`: `H ⊆ S`
and there is no arc `y → x` with `x ∈ H` and `y ∈ S \ H`. -/
def Undominated (S H : Finset V) : Prop :=
  H ⊆ S ∧ ∀ x ∈ H, ∀ y ∈ S, y ∉ H → ¬ adj y x

/-- `p = [v₀, v₁, …, vₘ]` is a directed path of the digraph induced on `S` with at least one
vertex: its vertices are distinct, lie in `S`, and `vᵢ → vᵢ₊₁` is an arc for every i. -/
def IsDirPath (S : Finset V) (p : List V) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ (∀ v ∈ p, v ∈ S) ∧ p.IsChain adj

/-- One move of Pyramid Nim: from position `S`, remove the vertices of an undominated directed
path `P` with at least one vertex; `S'` is what is left. -/
def Move (S S' : Finset V) : Prop :=
  ∃ p : List V, IsDirPath adj S p ∧ Undominated adj S p.toFinset ∧ S' = S \ p.toFinset

variable {adj}

theorem Move.card_lt {S S' : Finset V} (h : Move adj S S') : S'.card < S.card := by
  obtain ⟨p, ⟨hne, -, hS, -⟩, -, rfl⟩ := h
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil p hne
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun h => ?_⟩
  have : v ∈ S \ p.toFinset := by rw [h]; exact hS v hv
  simp [hv] at this

theorem Move.subset {S S' : Finset V} (h : Move adj S S') : S' ⊆ S := by
  obtain ⟨p, -, -, rfl⟩ := h
  exact Finset.sdiff_subset

/-- The minimum excluded value of a set of natural numbers. -/
noncomputable def mex (s : Set ℕ) : ℕ := sInf sᶜ

theorem mex_eq_of {s : Set ℕ} {g : ℕ} (h1 : ∀ w < g, w ∈ s) (h2 : g ∉ s) : mex s = g := by
  unfold mex
  apply le_antisymm (Nat.sInf_le h2)
  apply le_csInf ⟨g, h2⟩
  intro b hb
  by_contra hlt
  exact hb (h1 b (not_le.1 hlt))

theorem mex_not_mem {s : Set ℕ} (hs : s.Finite) : mex s ∉ s :=
  Nat.sInf_mem hs.infinite_compl.nonempty

variable (adj)

/-- The Grundy value of a position: the mex of the Grundy values of its options.
(Defined by well-founded recursion on the number of remaining vertices; the side condition
`S'.card < S.card` is automatic for a move, see `grundy_eq`.) -/
noncomputable def grundy (S : Finset V) : ℕ :=
  mex {m | ∃ S' : Finset V, ∃ _ : S'.card < S.card, Move adj S S' ∧ grundy S' = m}
termination_by S.card

/-- The defining equation: `grundy S = mex {grundy S' | S' an option of S}`. -/
theorem grundy_eq (S : Finset V) :
    grundy adj S = mex {m | ∃ S', Move adj S S' ∧ grundy adj S' = m} := by
  rw [grundy]
  congr 1
  ext m
  constructor
  · rintro ⟨S', -, h, rfl⟩; exact ⟨S', h, rfl⟩
  · rintro ⟨S', h, rfl⟩; exact ⟨S', h.card_lt, h, rfl⟩

variable {adj}

theorem options_finite (S : Finset V) :
    {m | ∃ S', Move adj S S' ∧ grundy adj S' = m}.Finite := by
  apply (S.powerset.image (grundy adj)).finite_toSet.subset
  rintro m ⟨S', h, rfl⟩
  simp only [coe_image, Set.mem_image, mem_coe, mem_powerset]
  exact ⟨S', h.subset, rfl⟩

/-- To show `grundy S = g`: every value below `g` is the Grundy value of an option, and no option
has Grundy value `g`. -/
theorem grundy_eq_of {S : Finset V} {g : ℕ}
    (h1 : ∀ w < g, ∃ S', Move adj S S' ∧ grundy adj S' = w)
    (h2 : ∀ S', Move adj S S' → grundy adj S' ≠ g) : grundy adj S = g := by
  rw [grundy_eq]
  apply mex_eq_of h1
  rintro ⟨S', h, hg⟩
  exact h2 S' h hg

/-- A position never has the same Grundy value as one of its options. -/
theorem grundy_ne_of_move {S S' : Finset V} (h : Move adj S S') :
    grundy adj S ≠ grundy adj S' := by
  intro hg
  apply mex_not_mem (options_finite (adj := adj) S)
  rw [← grundy_eq]
  exact ⟨S', h, hg.symm⟩

end Game

end PyrNim
