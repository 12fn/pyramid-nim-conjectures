/- Kernel check for Grundy value 2: no position in `bv 2` has an option in `bv 2`, and every
position in a bitmap of a larger value has an option in `bv 2`.  (1,120 move kinds, bit-parallel
over all 9,694,845 positions; about 10 s and 21 GB of kernel memory.) -/
import PyrNim.Code
namespace PyrNim.Code
theorem chk02 : (bv 2 &&& optOf (bv 2)) = 0 ∧ (above 2 &&& optOf (bv 2)) = above 2 := by
  decide +kernel
end PyrNim.Code
