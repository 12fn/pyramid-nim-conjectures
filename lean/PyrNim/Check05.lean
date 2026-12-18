/- Kernel check for Grundy value 5: no position in `bv 5` has an option in `bv 5`, and every
position in a bitmap of a larger value has an option in `bv 5`.  (1,120 move kinds, bit-parallel
over all 9,694,845 positions; about 10 s and 21 GB of kernel memory.) -/
import PyrNim.Code
namespace PyrNim.Code
theorem chk05 : (bv 5 &&& optOf (bv 5)) = 0 ∧ (above 5 &&& optOf (bv 5)) = above 5 := by
  decide +kernel
end PyrNim.Code
