import ThetaNNNOne.ConvolutionComparison

/-!
# The first synchronized cross inequality
-/

namespace ThetaNNNOne

theorem firstSyncCross_all (n k : Nat) : FirstSyncCross (U n) (V n) k := by
  cases k with
  | zero => exact firstSyncCross_zero n
  | succ k =>
      exact firstSyncCross_succ_of_convolution_comparison n k
        (convolution_comparison_all n k)

end ThetaNNNOne
