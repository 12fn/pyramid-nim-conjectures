/- Kernel check for Grundy value 16: no position in `bv 16` has an option in `bv 16`, and every
position in a bitmap of a larger value has an option in `bv 16`.  (1,120 move kinds, bit-parallel
over all 9,694,845 positions; about 10 s and 21 GB of kernel memory.) -/
import PyrNim.Code
namespace PyrNim.Code
theorem chk16 : (bv 16 &&& optOf (bv 16)) = 0 ∧ (above 16 &&& optOf (bv 16)) = above 16 := by
  decide +kernel
end PyrNim.Code
