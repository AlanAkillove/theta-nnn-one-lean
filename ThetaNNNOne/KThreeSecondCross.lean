import ThetaNNNOne.SecondCross
import ThetaNNNOne.PolynomialBounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

namespace ThetaNNNOne

/--
Cleared-denominator form of the manuscript's direct `k = 3` second-cross
calculation, in the stable `n >= 6` range.
-/
theorem secondSyncCross_three_identity (m : Nat) :
    480 * ((U (m + 6) 3 : Rat) * (V (m + 6) 3 : Rat)) =
      480 * ((U (m + 6) 4 : Rat) * (V (m + 6) 2 : Rat)) +
        ((m : Rat) + 6) ^ 3 * ((m : Rat) + 5) ^ 2 * ((m : Rat) + 4) *
          (10 * ((m : Rat) + 6) ^ 3 + 47 * ((m : Rat) + 6) ^ 2 -
            114 * ((m : Rat) + 6) + 9) := by
  have h1Nat : 2 * a (m + 6) 1 = (m + 6) * (m + 5) := by
    simpa [a_zero_right, show m + 6 - 1 = m + 5 by omega] using
      two_mul_a_one (m + 6)
  have h2Nat : 3 * a (m + 6) 2 = a (m + 6) 1 * (m + 4) := by
    simpa [show m + 6 - 2 = m + 4 by omega] using three_mul_a_two (m + 6)
  have h3Nat : 4 * a (m + 6) 3 = a (m + 6) 2 * (m + 3) := by
    simpa [show m + 6 - 3 = m + 3 by omega] using four_mul_a_three (m + 6)
  have h4Nat : 5 * a (m + 6) 4 = a (m + 6) 3 * (m + 2) := by
    simpa [show m + 6 - 4 = m + 2 by omega] using five_mul_a_four (m + 6)
  have h1 : (2 : Rat) * (a (m + 6) 1 : Rat) =
      ((m : Rat) + 6) * ((m : Rat) + 5) := by exact_mod_cast h1Nat
  have h2 : (3 : Rat) * (a (m + 6) 2 : Rat) =
      (a (m + 6) 1 : Rat) * ((m : Rat) + 4) := by exact_mod_cast h2Nat
  have h3 : (4 : Rat) * (a (m + 6) 3 : Rat) =
      (a (m + 6) 2 : Rat) * ((m : Rat) + 3) := by exact_mod_cast h3Nat
  have h4 : (5 : Rat) * (a (m + 6) 4 : Rat) =
      (a (m + 6) 3 : Rat) * ((m : Rat) + 2) := by exact_mod_cast h4Nat
  have ha1 : (a (m + 6) 1 : Rat) =
      ((m : Rat) + 6) * ((m : Rat) + 5) / 2 := by linarith
  have ha2 : (a (m + 6) 2 : Rat) =
      ((m : Rat) + 6) * ((m : Rat) + 5) * ((m : Rat) + 4) / 6 := by
    rw [show (a (m + 6) 2 : Rat) =
        (a (m + 6) 1 : Rat) * ((m : Rat) + 4) / 3 by linarith]
    rw [ha1]
    ring
  have ha3 : (a (m + 6) 3 : Rat) =
      ((m : Rat) + 6) * ((m : Rat) + 5) * ((m : Rat) + 4) *
        ((m : Rat) + 3) / 24 := by
    rw [show (a (m + 6) 3 : Rat) =
        (a (m + 6) 2 : Rat) * ((m : Rat) + 3) / 4 by linarith]
    rw [ha2]
    ring
  have ha4 : (a (m + 6) 4 : Rat) =
      ((m : Rat) + 6) * ((m : Rat) + 5) * ((m : Rat) + 4) *
        ((m : Rat) + 3) * ((m : Rat) + 2) / 120 := by
    rw [show (a (m + 6) 4 : Rat) =
        (a (m + 6) 3 : Rat) * ((m : Rat) + 2) / 5 by linarith]
    rw [ha3]
    ring
  rw [U_three, V_three, U_four, V_two]
  simp only [fCoeff_succ]
  push_cast
  rw [ha1, ha2, ha3, ha4]
  ring

theorem secondSyncCross_three_large (m : Nat) :
    SecondSyncCross (U (m + 6)) (V (m + 6)) 3 := by
  unfold SecondSyncCross
  change U (m + 6) 4 * V (m + 6) 2 <= U (m + 6) 3 * V (m + 6) 3
  have hidentity := secondSyncCross_three_identity m
  have hcubic : 0 <=
      10 * ((m : Rat) + 6) ^ 3 + 47 * ((m : Rat) + 6) ^ 2 -
        114 * ((m : Rat) + 6) + 9 := by
    have hrewrite :
        10 * ((m : Rat) + 6) ^ 3 + 47 * ((m : Rat) + 6) ^ 2 -
            114 * ((m : Rat) + 6) + 9 = (kThreeCubic (m + 3) : Rat) := by
      unfold kThreeCubic
      push_cast
      ring
    rw [hrewrite]
    exact_mod_cast (le_of_lt (kThreeCubic_positive (m + 3)))
  have hnonneg :
      0 <= ((m : Rat) + 6) ^ 3 * ((m : Rat) + 5) ^ 2 * ((m : Rat) + 4) *
        (10 * ((m : Rat) + 6) ^ 3 + 47 * ((m : Rat) + 6) ^ 2 -
          114 * ((m : Rat) + 6) + 9) := by
    positivity
  have hboundRat :
      (U (m + 6) 4 : Rat) * (V (m + 6) 2 : Rat) <=
        (U (m + 6) 3 : Rat) * (V (m + 6) 3 : Rat) := by
    have hscaled :
        480 * ((U (m + 6) 4 : Rat) * (V (m + 6) 2 : Rat)) <=
          480 * ((U (m + 6) 3 : Rat) * (V (m + 6) 3 : Rat)) := by
      calc
        480 * ((U (m + 6) 4 : Rat) * (V (m + 6) 2 : Rat)) <=
            480 * ((U (m + 6) 4 : Rat) * (V (m + 6) 2 : Rat)) +
              ((m : Rat) + 6) ^ 3 * ((m : Rat) + 5) ^ 2 * ((m : Rat) + 4) *
                (10 * ((m : Rat) + 6) ^ 3 + 47 * ((m : Rat) + 6) ^ 2 -
                  114 * ((m : Rat) + 6) + 9) := le_add_of_nonneg_right hnonneg
        _ = 480 * ((U (m + 6) 3 : Rat) * (V (m + 6) 3 : Rat)) := by
          rw [← hidentity]
    linarith
  exact_mod_cast hboundRat

/-- The manuscript's direct `k = 3` calculation closes the second cross inequality. -/
theorem secondSyncCross_three_index {n : Nat} (hn : 3 <= n) :
    SecondSyncCross (U n) (V n) 3 := by
  by_cases hsmall : n <= 5
  · interval_cases n
    · exact secondSyncCross_three_parameter 3
    · exact secondSyncCross_four_parameter 3
    · exact secondSyncCross_five_parameter 3
  · have hnshape : n = (n - 6) + 6 := by omega
    rw [hnshape]
    exact secondSyncCross_three_large (n - 6)

end ThetaNNNOne
