/- Kernel check for Grundy value 9: no position in `bv 9` has an option in `bv 9`, and every
position in a bitmap of a larger value has an option in `bv 9`.  (1,120 move kinds, bit-parallel
over all 9,694,845 positions; about 10 s and 21 GB of kernel memory.) -/
import PyrNim.Code
namespace PyrNim.Code
theorem chk09 : (bv 9 &&& optOf (bv 9)) = 0 ∧ (above 9 &&& optOf (bv 9)) = above 9 := by
  decide +kernel
end PyrNim.Code
