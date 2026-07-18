import ThetaNNNOne.InteriorSecondCross
import ThetaNNNOne.KThreeSecondCross
import ThetaNNNOne.KFourSecondCross

/-!
# Global second synchronized cross theorem

This module packages the already verified second-cross branches into the
single public theorem `secondSyncCross_all`.
-/

namespace ThetaNNNOne

/-- The first transition boundary `k = n - 1` for the second cross. -/
theorem secondSyncCross_boundary_first {n : Nat} (hn : 5 <= n) :
    SecondSyncCross (U n) (V n) (n - 1) := by
  apply secondSyncCross_of_binomial_reference_bounds
  · exact referenceNumerator_positive_of_le (n := n) (k := n - 1) (by omega) (by omega)
  · rw [show n - 1 + 1 = n by omega]
    exact U_boundary_pred_reference_bound (n := n) (by omega)
  · exact V_boundary_first_reference_bound (n := n) hn

/-- The second transition boundary `k = n` for the second cross. -/
theorem secondSyncCross_boundary_second {n : Nat} (hn : 4 <= n) :
    SecondSyncCross (U n) (V n) n := by
  apply secondSyncCross_of_binomial_reference_bounds
  · exact referenceNumerator_positive_of_le (n := n) (k := n) (by omega) (by omega)
  · exact U_tail_reference_bound (n := n) (k := n) (by omega) (by omega)
  · exact V_boundary_second_reference_bound (n := n) hn

/-- The third transition boundary `k = n + 1` for the second cross. -/
theorem secondSyncCross_boundary_third {n : Nat} (hn : 3 <= n) :
    SecondSyncCross (U n) (V n) (n + 1) := by
  apply secondSyncCross_of_binomial_reference_bounds
  · exact referenceNumerator_positive_of_le (n := n) (k := n + 1) (by omega) (by omega)
  · exact U_tail_reference_bound (n := n) (k := n + 1) (by omega) (by omega)
  · exact V_boundary_third_reference_bound (n := n) hn

/--
The second synchronized cross inequality for all parameters and all indices.

The proof is only a dispatcher: the algebraic work lives in the direct
small-index checks, the transition-boundary modules, the interior reference
estimates, and the stable Pascal tail.
-/
theorem secondSyncCross_all (n k : Nat) : SecondSyncCross (U n) (V n) k := by
  by_cases hn0 : n = 0
  · subst n
    exact synchronized_zero_parameter.2.2.2.2.2 k
  by_cases hn1 : n = 1
  · subst n
    exact synchronized_one_parameter.2.2.2.2.2 k
  by_cases hn2 : n = 2
  · subst n
    exact secondSyncCross_two_parameter_two k
  by_cases hn3 : n = 3
  · subst n
    exact secondSyncCross_three_parameter k
  by_cases hn4 : n = 4
  · subst n
    exact secondSyncCross_four_parameter k
  by_cases hn5 : n = 5
  · subst n
    exact secondSyncCross_five_parameter k
  have hn6 : 6 <= n := by omega
  by_cases hk0 : k = 0
  · subst k
    exact secondSyncCross_zero n
  by_cases hk1 : k = 1
  · subst k
    exact secondSyncCross_one n
  by_cases hk2 : k = 2
  · subst k
    exact secondSyncCross_two n
  by_cases hk3 : k = 3
  · subst k
    exact secondSyncCross_three_index (by omega)
  by_cases hk4 : k = 4
  · subst k
    exact secondSyncCross_four_index (by omega)
  have hk5 : 5 <= k := by omega
  by_cases hInterior : k + 2 <= n
  · exact secondSyncCross_interior hk5 hInterior
  by_cases hkFirst : k = n - 1
  · subst k
    exact secondSyncCross_boundary_first (by omega)
  by_cases hkSecond : k = n
  · subst k
    exact secondSyncCross_boundary_second (by omega)
  by_cases hkThird : k = n + 1
  · subst k
    exact secondSyncCross_boundary_third (by omega)
  exact secondSyncCross_of_n_add_two_le (by omega) (by omega)

end ThetaNNNOne
