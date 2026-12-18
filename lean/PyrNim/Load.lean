/-
Loader for the (untrusted) certificate data.

`def_nat_from_file foo "path"` adds the declaration `def foo : ℕ := <literal>`, where the literal is the
little-endian number whose bytes are the contents of the file.  Nothing about the value is assumed:
it is plain data, and every property of it that the proofs use is checked by the kernel
(`decide +kernel`) in `PyrNim/Check*.lean`.  A wrong or corrupted file can only make those checks
fail; it cannot make a false theorem go through.

(Writing the 1.2 MB bitmaps as numerals in the source is not practical: Lean parses a numeral digit
by digit, which is quadratic in its length.)
-/
import Lean
open Lean Elab Command

namespace PyrNim.Load

/-- little-endian bytes `b[lo..hi)` as a natural number (divide and conquer, so it is fast). -/
partial def bytesToNat (b : ByteArray) (lo hi : Nat) : Nat :=
  if hi - lo ≤ 64 then
    (List.range (hi - lo)).foldr (fun k acc => acc * 256 + (b.get! (lo + k)).toNat) 0
  else
    let mid := (lo + hi) / 2
    bytesToNat b lo mid + (bytesToNat b mid hi <<< (8 * (mid - lo)))

/-- `def_nat_from_file foo "path"`: define `foo : ℕ` as the little-endian number stored in the file. -/
elab "def_nat_from_file " id:ident path:str : command => do
  let bytes ← IO.FS.readBinFile path.getString
  let v := bytesToNat bytes 0 bytes.size
  let declName := (← getCurrNamespace) ++ id.getId
  liftCoreM <| addDecl <| Declaration.defnDecl {
    name := declName, levelParams := [], type := mkConst ``Nat,
    value := mkRawNatLit v, hints := .abbrev, safety := .safe }

end PyrNim.Load
