/- Kernel check for Grundy value 8: no position in `bv 8` has an option in `bv 8`, and every
position in a bitmap of a larger value has an option in `bv 8`.  (1,120 move kinds, bit-parallel
over all 9,694,845 positions; about 10 s and 21 GB of kernel memory.) -/
import PyrNim.Code
namespace PyrNim.Code
theorem chk08 : (bv 8 &&& optOf (bv 8)) = 0 ∧ (above 8 &&& optOf (bv 8)) = above 8 := by
  decide +kernel
end PyrNim.Code
