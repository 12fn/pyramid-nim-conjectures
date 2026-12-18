/- Kernel check: every rank below NN = 9,694,845 is in one of the bitmaps `bv 0 … bv 19`. -/
import PyrNim.Code
namespace PyrNim.Code
theorem chkCover : (ALL &&& allBits) = ALL := by decide +kernel
end PyrNim.Code
