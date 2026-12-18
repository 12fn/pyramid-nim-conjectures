/- Kernel check for Grundy value 19: no position in `bv 19` has an option in `bv 19`, and every
position in a bitmap of a larger value has an option in `bv 19`.  (1,120 move kinds, bit-parallel
over all 9,694,845 positions; about 10 s and 21 GB of kernel memory.) -/
import PyrNim.Code
namespace PyrNim.Code
theorem chk19 : (bv 19 &&& optOf (bv 19)) = 0 ∧ (above 19 &&& optOf (bv 19)) = above 19 := by
  decide +kernel
end PyrNim.Code
