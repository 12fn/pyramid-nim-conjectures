/- Kernel check for Grundy value 7: no position in `bv 7` has an option in `bv 7`, and every
position in a bitmap of a larger value has an option in `bv 7`.  (1,120 move kinds, bit-parallel
over all 9,694,845 positions; about 10 s and 21 GB of kernel memory.) -/
import PyrNim.Code
namespace PyrNim.Code
theorem chk07 : (bv 7 &&& optOf (bv 7)) = 0 ∧ (above 7 &&& optOf (bv 7)) = above 7 := by
  decide +kernel
end PyrNim.Code
