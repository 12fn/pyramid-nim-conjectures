/- Kernel check for Grundy value 3: no position in `bv 3` has an option in `bv 3`, and every
position in a bitmap of a larger value has an option in `bv 3`.  (1,120 move kinds, bit-parallel
over all 9,694,845 positions; about 10 s and 21 GB of kernel memory.) -/
import PyrNim.Code
namespace PyrNim.Code
theorem chk03 : (bv 3 &&& optOf (bv 3)) = 0 ∧ (above 3 &&& optOf (bv 3)) = above 3 := by
  decide +kernel
end PyrNim.Code
