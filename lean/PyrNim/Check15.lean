/- Kernel check for Grundy value 15: no position in `bv 15` has an option in `bv 15`, and every
position in a bitmap of a larger value has an option in `bv 15`.  (1,120 move kinds, bit-parallel
over all 9,694,845 positions; about 10 s and 21 GB of kernel memory.) -/
import PyrNim.Code
namespace PyrNim.Code
theorem chk15 : (bv 15 &&& optOf (bv 15)) = 0 ∧ (above 15 &&& optOf (bv 15)) = above 15 := by
  decide +kernel
end PyrNim.Code
