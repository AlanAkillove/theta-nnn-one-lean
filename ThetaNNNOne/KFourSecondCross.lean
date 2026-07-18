import ThetaNNNOne.SecondCross
import ThetaNNNOne.DirectBounds

namespace ThetaNNNOne

/-- The manuscript's explicit `k = 4` estimates close the second cross inequality. -/
theorem secondSyncCross_four_index {n : Nat} (hn : 3 <= n) :
    SecondSyncCross (U n) (V n) 4 := by
  have hnshape : n = (n - 3) + 3 := by omega
  rw [hnshape]
  apply secondSyncCross_of_binomial_reference_bounds
  · exact referenceNumerator_positive_of_le (by omega) (by omega)
  · change 6 * U ((n - 3) + 3) 5 <=
      (2 * ((n - 3) + 3) - 5) * U ((n - 3) + 3) 4
    exact U_four_reference_bound (n - 3)
  · change (2 * ((n - 3) + 3) - 5) * V ((n - 3) + 3) 3 <=
      6 * V ((n - 3) + 3) 4
    exact V_four_reference_bound (n - 3)

end ThetaNNNOne
