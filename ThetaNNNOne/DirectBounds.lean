import ThetaNNNOne.PolynomialBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Direct low-index reference bounds

This module formalizes the explicit `k=3,4` calculations from the
synchronized-core proof after shifting `n = m + 3`.
-/

namespace ThetaNNNOne

/-- Cleared-denominator identity for the `k=4` `V`-side reference bound. -/
theorem V_four_reference_identity (m : Nat) :
    (24 * V (m + 3) 4 : Int) =
      4 * (2 * (m : Int) + 1) * V (m + 3) 3 +
        ((m : Int) + 3) ^ 2 * ((m : Int) + 2) ^ 3 := by
  rw [V_four, V_three]
  simp only [fCoeff_succ]
  have h1Nat : 2 * a (m + 3) 1 = (m + 3) * (m + 2) := by
    simpa [a_zero_right, show m + 3 - 1 = m + 2 by omega] using
      two_mul_a_one (m + 3)
  have h2Nat : 3 * a (m + 3) 2 = a (m + 3) 1 * (m + 1) := by
    simpa [show m + 3 - 2 = m + 1 by omega] using three_mul_a_two (m + 3)
  have h3Nat : 4 * a (m + 3) 3 = a (m + 3) 2 * m := by
    simpa [show m + 3 - 3 = m by omega] using four_mul_a_three (m + 3)
  have h1 : (2 : Int) * (a (m + 3) 1 : Int) =
      ((m : Int) + 3) * ((m : Int) + 2) := by
    exact_mod_cast h1Nat
  have h2 : (3 : Int) * (a (m + 3) 2 : Int) =
      (a (m + 3) 1 : Int) * ((m : Int) + 1) := by
    exact_mod_cast h2Nat
  have h3 : (4 : Int) * (a (m + 3) 3 : Int) =
      (a (m + 3) 2 : Int) * (m : Int) := by
    exact_mod_cast h3Nat
  push_cast at h1 h2 h3 ⊢
  linear_combination
    (18 * ((m : Int) + 3)) * h3 +
      (16 * (a (m + 3) 1 : Int) - ((m : Int) + 3) * (2 * (m : Int) + 4)) * h2 +
      ((4 * (m : Int) + 6) * (a (m + 3) 1 : Int) +
      ((m : Int) + 3) * ((m : Int) + 2) ^ 2) * h1

/-- The `k = 4` right-hand reference-ratio bound from the manuscript. -/
theorem V_four_reference_bound (m : Nat) :
    (2 * (m + 3) - 5) * V (m + 3) 3 <= 6 * V (m + 3) 4 := by
  have hfactor : 2 * (m + 3) - 5 = 2 * m + 1 := by omega
  rw [hfactor]
  have hidentity := V_four_reference_identity m
  have hnonneg :
      0 <= ((m : Int) + 3) ^ 2 * ((m : Int) + 2) ^ 3 := by
    exact mul_nonneg (sq_nonneg _) (pow_nonneg (by omega) _)
  have hbound :
      (2 * (m : Int) + 1) * (V (m + 3) 3 : Int) <=
        6 * (V (m + 3) 4 : Int) := by
    have hscaled :
        4 * ((2 * (m : Int) + 1) * (V (m + 3) 3 : Int)) <=
          4 * (6 * (V (m + 3) 4 : Int)) := by
      calc
        4 * ((2 * (m : Int) + 1) * (V (m + 3) 3 : Int)) =
            4 * (2 * (m : Int) + 1) * (V (m + 3) 3 : Int) := by ring
        _ <= 4 * (2 * (m : Int) + 1) * (V (m + 3) 3 : Int) +
            ((m : Int) + 3) ^ 2 * ((m : Int) + 2) ^ 3 :=
          le_add_of_nonneg_right hnonneg
        _ = 4 * (6 * (V (m + 3) 4 : Int)) := by rw [← hidentity]; ring
    linarith
  exact_mod_cast hbound

/-- Cleared-denominator `k = 4` identity on the `U` side for `n >= 5`. -/
theorem U_four_reference_identity (m : Nat) :
    360 * (2 * (m : Rat) + 5) * (U (m + 5) 4 : Rat) =
      2160 * (U (m + 5) 5 : Rat) +
        ((m : Rat) + 5) ^ 2 * ((m : Rat) + 4) * ((m : Rat) + 3) *
          (2 * ((m : Rat) + 5) ^ 3 + 28 * ((m : Rat) + 5) ^ 2 -
            155 * ((m : Rat) + 5) + 179) := by
  have h1Nat : 2 * a (m + 5) 1 = (m + 5) * (m + 4) := by
    simpa [a_zero_right, show m + 5 - 1 = m + 4 by omega] using
      two_mul_a_one (m + 5)
  have h2Nat : 3 * a (m + 5) 2 = a (m + 5) 1 * (m + 3) := by
    simpa [show m + 5 - 2 = m + 3 by omega] using three_mul_a_two (m + 5)
  have h3Nat : 4 * a (m + 5) 3 = a (m + 5) 2 * (m + 2) := by
    simpa [show m + 5 - 3 = m + 2 by omega] using four_mul_a_three (m + 5)
  have h4Nat : 5 * a (m + 5) 4 = a (m + 5) 3 * (m + 1) := by
    simpa [show m + 5 - 4 = m + 1 by omega] using five_mul_a_four (m + 5)
  have h5Nat : 6 * a (m + 5) 5 = a (m + 5) 4 * m := by
    simpa [show m + 5 - 5 = m by omega] using six_mul_a_five (m + 5)
  have h1 : (2 : Rat) * (a (m + 5) 1 : Rat) =
      ((m : Rat) + 5) * ((m : Rat) + 4) := by exact_mod_cast h1Nat
  have h2 : (3 : Rat) * (a (m + 5) 2 : Rat) =
      (a (m + 5) 1 : Rat) * ((m : Rat) + 3) := by exact_mod_cast h2Nat
  have h3 : (4 : Rat) * (a (m + 5) 3 : Rat) =
      (a (m + 5) 2 : Rat) * ((m : Rat) + 2) := by exact_mod_cast h3Nat
  have h4 : (5 : Rat) * (a (m + 5) 4 : Rat) =
      (a (m + 5) 3 : Rat) * ((m : Rat) + 1) := by exact_mod_cast h4Nat
  have h5 : (6 : Rat) * (a (m + 5) 5 : Rat) =
      (a (m + 5) 4 : Rat) * (m : Rat) := by exact_mod_cast h5Nat
  have ha1 : (a (m + 5) 1 : Rat) =
      ((m : Rat) + 5) * ((m : Rat) + 4) / 2 := by linarith
  have ha2 : (a (m + 5) 2 : Rat) =
      ((m : Rat) + 5) * ((m : Rat) + 4) * ((m : Rat) + 3) / 6 := by
    rw [show (a (m + 5) 2 : Rat) = (a (m + 5) 1 : Rat) * ((m : Rat) + 3) / 3 by linarith]
    rw [ha1]
    ring
  have ha3 : (a (m + 5) 3 : Rat) =
      ((m : Rat) + 5) * ((m : Rat) + 4) * ((m : Rat) + 3) * ((m : Rat) + 2) / 24 := by
    rw [show (a (m + 5) 3 : Rat) = (a (m + 5) 2 : Rat) * ((m : Rat) + 2) / 4 by linarith]
    rw [ha2]
    ring
  have ha4 : (a (m + 5) 4 : Rat) =
      ((m : Rat) + 5) * ((m : Rat) + 4) * ((m : Rat) + 3) * ((m : Rat) + 2) *
        ((m : Rat) + 1) / 120 := by
    rw [show (a (m + 5) 4 : Rat) = (a (m + 5) 3 : Rat) * ((m : Rat) + 1) / 5 by linarith]
    rw [ha3]
    ring
  have ha5 : (a (m + 5) 5 : Rat) =
      ((m : Rat) + 5) * ((m : Rat) + 4) * ((m : Rat) + 3) * ((m : Rat) + 2) *
        ((m : Rat) + 1) * (m : Rat) / 720 := by
    rw [show (a (m + 5) 5 : Rat) = (a (m + 5) 4 : Rat) * (m : Rat) / 6 by linarith]
    rw [ha4]
    ring
  rw [U_four, U_five]
  simp only [fCoeff_succ]
  push_cast
  rw [ha1, ha2, ha3, ha4, ha5]
  ring

/-- The `k = 4` left-hand reference-ratio bound from the manuscript. -/
theorem U_four_reference_bound (m : Nat) :
    (2 * (m + 3) - 5) * U (m + 3) 4 >= 6 * U (m + 3) 5 := by
  cases m with
  | zero => native_decide
  | succ m =>
    cases m with
    | zero => native_decide
    | succ m =>
      have hfactor : 2 * ((m + 2) + 3) - 5 = 2 * m + 5 := by omega
      rw [hfactor]
      have hidentity := U_four_reference_identity m
      have hcubic : 0 <=
          2 * ((m : Rat) + 5) ^ 3 + 28 * ((m : Rat) + 5) ^ 2 -
            155 * ((m : Rat) + 5) + 179 := by
        have hrewrite :
            2 * ((m : Rat) + 5) ^ 3 + 28 * ((m : Rat) + 5) ^ 2 -
                155 * ((m : Rat) + 5) + 179 = (kFourUCubic (m + 2) : Rat) := by
          unfold kFourUCubic
          push_cast
          ring
        rw [hrewrite]
        exact_mod_cast (le_of_lt (kFourUCubic_positive (m + 2)))
      have hnonneg : 0 <=
          ((m : Rat) + 5) ^ 2 * ((m : Rat) + 4) * ((m : Rat) + 3) *
            (2 * ((m : Rat) + 5) ^ 3 + 28 * ((m : Rat) + 5) ^ 2 -
              155 * ((m : Rat) + 5) + 179) := by
        positivity
      have hbound :
          6 * (U (m + 5) 5 : Rat) <=
            (2 * (m : Rat) + 5) * (U (m + 5) 4 : Rat) := by
        have hscaled :
            360 * (6 * (U (m + 5) 5 : Rat)) <=
              360 * ((2 * (m : Rat) + 5) * (U (m + 5) 4 : Rat)) := by
          calc
            360 * (6 * (U (m + 5) 5 : Rat)) = 2160 * (U (m + 5) 5 : Rat) := by ring
            _ <= 2160 * (U (m + 5) 5 : Rat) +
                ((m : Rat) + 5) ^ 2 * ((m : Rat) + 4) * ((m : Rat) + 3) *
                  (2 * ((m : Rat) + 5) ^ 3 + 28 * ((m : Rat) + 5) ^ 2 -
                    155 * ((m : Rat) + 5) + 179) := le_add_of_nonneg_right hnonneg
            _ = 360 * ((2 * (m : Rat) + 5) * (U (m + 5) 4 : Rat)) := by
              rw [← hidentity]
              ring
        linarith
      exact_mod_cast hbound

end ThetaNNNOne
