/- Kernel check for Grundy value 11: no position in `bv 11` has an option in `bv 11`, and every
position in a bitmap of a larger value has an option in `bv 11`.  (1,120 move kinds, bit-parallel
over all 9,694,845 positions; about 10 s and 21 GB of kernel memory.) -/
import PyrNim.Code
namespace PyrNim.Code
theorem chk11 : (bv 11 &&& optOf (bv 11)) = 0 ∧ (above 11 &&& optOf (bv 11)) = above 11 := by
  decide +kernel
end PyrNim.Code
