/- Kernel check for Grundy value 10: no position in `bv 10` has an option in `bv 10`, and every
position in a bitmap of a larger value has an option in `bv 10`.  (1,120 move kinds, bit-parallel
over all 9,694,845 positions; about 10 s and 21 GB of kernel memory.) -/
import PyrNim.Code
namespace PyrNim.Code
theorem chk10 : (bv 10 &&& optOf (bv 10)) = 0 ∧ (above 10 &&& optOf (bv 10)) = above 10 := by
  decide +kernel
end PyrNim.Code
