/- Kernel check for Grundy value 6: no position in `bv 6` has an option in `bv 6`, and every
position in a bitmap of a larger value has an option in `bv 6`.  (1,120 move kinds, bit-parallel
over all 9,694,845 positions; about 10 s and 21 GB of kernel memory.) -/
import PyrNim.Code
namespace PyrNim.Code
theorem chk06 : (bv 6 &&& optOf (bv 6)) = 0 ∧ (above 6 &&& optOf (bv 6)) = above 6 := by
  decide +kernel
end PyrNim.Code
