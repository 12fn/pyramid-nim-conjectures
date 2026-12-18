/- Kernel check for Grundy value 0: no position in `bv 0` has an option in `bv 0`, and every
position in a bitmap of a larger value has an option in `bv 0`.  (1,120 move kinds, bit-parallel
over all 9,694,845 positions; about 10 s and 21 GB of kernel memory.) -/
import PyrNim.Code
namespace PyrNim.Code
theorem chk00 : (bv 0 &&& optOf (bv 0)) = 0 ∧ (above 0 &&& optOf (bv 0)) = above 0 := by
  decide +kernel
end PyrNim.Code
