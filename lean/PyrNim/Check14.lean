/- Kernel check for Grundy value 14: no position in `bv 14` has an option in `bv 14`, and every
position in a bitmap of a larger value has an option in `bv 14`.  (1,120 move kinds, bit-parallel
over all 9,694,845 positions; about 10 s and 21 GB of kernel memory.) -/
import PyrNim.Code
namespace PyrNim.Code
theorem chk14 : (bv 14 &&& optOf (bv 14)) = 0 ∧ (above 14 &&& optOf (bv 14)) = above 14 := by
  decide +kernel
end PyrNim.Code
