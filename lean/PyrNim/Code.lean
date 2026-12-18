/-
The efficient checker (computational part).  Nothing here is a definition of the game: the honest
definitions are in `PyrNim/Game.lean` and `PyrNim/Pyramid.lean`; `PyrNim/Sound.lean` proves that a
successful run of this checker determines the honest Grundy values.

Positions of T_14 reachable from T_14 are T_14 minus a Young diagram λ (λ a = number of removed
squares among those with exactly a squares to their left in their row).  They are numbered by
their lexicographic rank
  rank λ = Σ_a P a (λ a),
where `P a y` = number of valid tails (λ a, …, λ 13) with λ a < y.  The table
`Ptab` is generated; the only properties of it that the proofs use (the recurrence and
monotonicity) are checked by `decide` in `Sound.lean`.  A set of positions is a bitmap over ranks.
For every kind of move (raise one row of λ, or lengthen one column of λ) the rank of the option is
rank + δ, with δ depending only on the move kind, and the positions where the move kind applies
form a bitmap `mask t`, built from the block structure of the ranks (`lift`).
-/
import PyrNim.Data

namespace PyrNim.Code

/-- rank table for n = 14: row a lists P a y for y = 0 .. 15 - a. (Generated; its defining
recurrence is checked by `decide` in `Sound.lean`.) -/
def Ptab : List (List Nat) :=
  [[0,1,15,119,663,2907,10659,33915,95931,245157,572033,1225785,2414425,4345965,7020405,9694845],
  [0,1,14,104,544,2244,7752,23256,62016,149226,326876,653752,1188640,1931540,2674440],
  [0,1,13,90,440,1700,5508,15504,38760,87210,177650,326876,534888,742900],
  [0,1,12,77,350,1260,3808,9996,23256,48450,90440,149226,208012],
  [0,1,11,65,273,910,2548,6188,13260,25194,41990,58786],
  [0,1,10,54,208,637,1638,3640,7072,11934,16796],
  [0,1,9,44,154,429,1001,2002,3432,4862],
  [0,1,8,35,110,275,572,1001,1430],
  [0,1,7,27,75,165,297,429],
  [0,1,6,20,48,90,132],
  [0,1,5,14,28,42],
  [0,1,4,9,14],
  [0,1,3,5],
  [0,1,2]]

def P (a y : Nat) : Nat := (Ptab.getD a []).getD y 0

/-- block size: number of positions in block y of level a. -/
def sz (a y : Nat) : Nat := P a (y+1) - P a y

/-- number of positions = Catalan 15. -/
def NN : Nat := P 0 15
def ALL : Nat := 2 ^ NN - 1

/-- bits lo .. hi-1 -/
def ival (lo hi : Nat) : Nat := 2 ^ hi - 2 ^ lo

/-- lift a bitmap over the tails of level a+1 to level a: block y (positions with λ a = y) gets
the first `sz a y` bits of m, placed at offset P a y. -/
def liftAux (a m : Nat) : Nat → Nat
  | 0 => 0
  | y+1 => liftAux a m y ||| ((m &&& (2 ^ sz a y - 1)) <<< P a y)

def lift (a m : Nat) : Nat := liftAux a m (15 - a)

/-- lift a bitmap from level a up k levels -/
def liftFrom : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | k+1, a, m => liftFrom k (a-1) (lift (a-1) m)

/-- positions with λ a = x -/
def eqMask (a x : Nat) : Nat := liftFrom a a (ival (P a x) (P a (x+1)))
/-- positions with λ a ≥ w -/
def geMask (a w : Nat) : Nat := liftFrom a a (ival (P a w) (P a (15 - a)))

/-- positions with λ j = b for all a ≤ j < a + len -/
def colEq (a b : Nat) : Nat → Nat
  | 0 => ALL
  | len+1 => colEq a b len &&& eqMask (a + len) b

/-- move kinds: `row a x w`: raise λ a from x to w; `col a b len`: add the cells (j, b),
a ≤ j < a + len, a column of λ that had length b in rows a .. a+len-1. -/
inductive MK where
  | row (a x w : Nat)
  | col (a b len : Nat)

def upMask (a w : Nat) : Nat := if a = 0 then ALL else geMask (a-1) w

def mask : MK → Nat
  | .row a x w => eqMask a x &&& upMask a w
  | .col a b len => colEq a b len &&& upMask a (b+1)

def colDelta (a b : Nat) : Nat → Nat
  | 0 => 0
  | len+1 => colDelta a b len + (P (a+len) (b+1) - P (a+len) b)

def delta : MK → Nat
  | .row a x w => P a w - P a x
  | .col a b len => colDelta a b len

/-- all move kinds for n = 14: rows 0 ≤ x < w ≤ 14 - a; columns len ≥ 1, (a+len-1) + b ≤ 13. -/
def allMK : List MK :=
  ((List.range 14).flatMap fun a => (List.range (15 - a)).flatMap fun x =>
      ((List.range (15 - a)).filter (fun w => x < w)).map fun w => MK.row a x w) ++
  ((List.range 14).flatMap fun a => (List.range (14 - a)).flatMap fun b =>
      ((List.range (15 - a)).filter (fun len => 1 ≤ len ∧ a + len + b ≤ 14)).map fun len => MK.col a b len)

/-- positions having an option in the set B -/
def optOf (B : Nat) : Nat := allMK.foldl (fun acc t => acc ||| ((B >>> delta t) &&& mask t)) 0

/-- the certificate: bit r of `bv v` claims that the position of rank r has Grundy value v -/
noncomputable def bv (v : Nat) : Nat := PyrNim.Data.bv v

/-- union of the bitmaps of the values `> v` -/
noncomputable def above (v : Nat) : Nat :=
  (List.range 20).foldl (fun acc u => acc ||| (if v < u then bv u else 0)) 0

/-- union of all the bitmaps -/
noncomputable def allBits : Nat := (List.range 20).foldl (fun acc u => acc ||| bv u) 0

end PyrNim.Code
