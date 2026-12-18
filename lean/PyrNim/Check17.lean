/- Kernel check for Grundy value 17: no position in `bv 17` has an option in `bv 17`, and every
position in a bitmap of a larger value has an option in `bv 17`.  (1,120 move kinds, bit-parallel
over all 9,694,845 positions; about 10 s and 21 GB of kernel memory.) -/
import PyrNim.Code
namespace PyrNim.Code
theorem chk17 : (bv 17 &&& optOf (bv 17)) = 0 ∧ (above 17 &&& optOf (bv 17)) = above 17 := by
  decide +kernel
end PyrNim.Code
