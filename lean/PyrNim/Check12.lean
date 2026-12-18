/- Kernel check for Grundy value 12: no position in `bv 12` has an option in `bv 12`, and every
position in a bitmap of a larger value has an option in `bv 12`.  (1,120 move kinds, bit-parallel
over all 9,694,845 positions; about 10 s and 21 GB of kernel memory.) -/
import PyrNim.Code
namespace PyrNim.Code
theorem chk12 : (bv 12 &&& optOf (bv 12)) = 0 ∧ (above 12 &&& optOf (bv 12)) = above 12 := by
  decide +kernel
end PyrNim.Code
