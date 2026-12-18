/- Kernel check for Grundy value 4: no position in `bv 4` has an option in `bv 4`, and every
position in a bitmap of a larger value has an option in `bv 4`.  (1,120 move kinds, bit-parallel
over all 9,694,845 positions; about 10 s and 21 GB of kernel memory.) -/
import PyrNim.Code
namespace PyrNim.Code
theorem chk04 : (bv 4 &&& optOf (bv 4)) = 0 ∧ (above 4 &&& optOf (bv 4)) = above 4 := by
  decide +kernel
end PyrNim.Code
