/- Kernel check for Grundy value 18: no position in `bv 18` has an option in `bv 18`, and every
position in a bitmap of a larger value has an option in `bv 18`.  (1,120 move kinds, bit-parallel
over all 9,694,845 positions; about 10 s and 21 GB of kernel memory.) -/
import PyrNim.Code
namespace PyrNim.Code
theorem chk18 : (bv 18 &&& optOf (bv 18)) = 0 ∧ (above 18 &&& optOf (bv 18)) = above 18 := by
  decide +kernel
end PyrNim.Code
