/- Kernel check for Grundy value 1: no position in `bv 1` has an option in `bv 1`, and every
position in a bitmap of a larger value has an option in `bv 1`.  (1,120 move kinds, bit-parallel
over all 9,694,845 positions; about 10 s and 21 GB of kernel memory.) -/
import PyrNim.Code
namespace PyrNim.Code
theorem chk01 : (bv 1 &&& optOf (bv 1)) = 0 ∧ (above 1 &&& optOf (bv 1)) = above 1 := by
  decide +kernel
end PyrNim.Code
