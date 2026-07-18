import ThetaNNNOne.LowDegree
import ThetaNNNOne.BinomialLemmas
import ThetaNNNOne.Relations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Defect two: `h_2^2` versus `h_1 h_3`

Proposition (Defect two) in `main.tex`: for every `n >= 1`,
`h_2^2 - h_1 h_3 = n^2(n-1)/16 * phi(n)`, where
`phi(n) = -2n^6 + 54n^5 - 84n^4 + 49n^3 - 14n^2 - n + 2`.

Consequently `h_2^2 < h_1 h_3` exactly for integers `n >= 26`, while for
`1 <= n <= 25` the gap `h_2^2 - h_1 h_3` is nonnegative (zero at `n = 1`,
strictly positive for `2 <= n <= 25`).
-/

namespace ThetaNNNOne

/-! ## Closed forms over `Rat` -/

private theorem a_one_closed_rat (n : Nat) :
    (a n 1 : Rat) = (n : Rat) * ((n : Rat) - 1) / 2 := by
  by_cases hn : 1 <= n
  · have h := two_mul_a_one n
    have hcast : (2 : Rat) * (a n 1 : Rat) =
        (n : Rat) * ((n : Rat) - 1) := by
      have h' : (2 : Rat) * (a n 1 : Rat) =
          (a n 0 : Rat) * ((n - 1 : Nat) : Rat) := by
        exact_mod_cast h
      rw [a_zero_right] at h'
      have hnminus : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
        have hInt : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
        exact_mod_cast hInt
      simpa [hnminus] using h'
    linarith
  · have : n = 0 := by omega
    subst this
    simp [a, Nat.choose]

private theorem a_two_closed_rat (n : Nat) :
    (a n 2 : Rat) = (n : Rat) * ((n : Rat) - 1) * ((n : Rat) - 2) / 6 := by
  by_cases hn : 2 <= n
  · have h := three_mul_a_two n
    have hcast : (3 : Rat) * (a n 2 : Rat) =
        (a n 1 : Rat) * ((n : Rat) - 2) := by
      have h' : (3 : Rat) * (a n 2 : Rat) =
          (a n 1 : Rat) * ((n - 2 : Nat) : Rat) := by
        exact_mod_cast h
      have hnminus : ((n - 2 : Nat) : Rat) = (n : Rat) - 2 := by
        have hInt : ((n - 2 : Nat) : Int) = (n : Int) - 2 := by omega
        exact_mod_cast hInt
      simpa [hnminus] using h'
    rw [a_one_closed_rat n] at hcast
    linarith
  · have : n <= 1 := by omega
    interval_cases n <;> simp [a, Nat.choose]

private theorem a_three_closed_rat (n : Nat) :
    (a n 3 : Rat) =
      (n : Rat) * ((n : Rat) - 1) * ((n : Rat) - 2) * ((n : Rat) - 3) / 24 := by
  by_cases hn : 3 <= n
  · have h := four_mul_a_three n
    have hcast : (4 : Rat) * (a n 3 : Rat) =
        (a n 2 : Rat) * ((n : Rat) - 3) := by
      have h' : (4 : Rat) * (a n 3 : Rat) =
          (a n 2 : Rat) * ((n - 3 : Nat) : Rat) := by
        exact_mod_cast h
      have hnminus : ((n - 3 : Nat) : Rat) = (n : Rat) - 3 := by
        have hInt : ((n - 3 : Nat) : Int) = (n : Int) - 3 := by omega
        exact_mod_cast hInt
      simpa [hnminus] using h'
    rw [a_two_closed_rat n] at hcast
    linarith
  · have : n <= 2 := by omega
    interval_cases n <;> simp [a, Nat.choose]

/-- The manuscript degree-six factor `phi(n)`. -/
def defectTwoPoly (n : Rat) : Rat :=
  -2 * n ^ 6 + 54 * n ^ 5 - 84 * n ^ 4 + 49 * n ^ 3 - 14 * n ^ 2 - n + 2

/-- Manuscript closed form of the defect-two gap, as an `Int` difference. -/
theorem defect_two_identity (n : Nat) :
    ((hCoeff n 2 * hCoeff n 2 : Int) - (hCoeff n 1 * hCoeff n 3 : Int) : Rat) =
      (n : Rat) ^ 2 * ((n : Rat) - 1) / 16 * defectTwoPoly (n : Rat) := by
  have hf1 : fCoeff n 1 = a n 1 := fCoeff_pos (by decide)
  have hf2 : fCoeff n 2 = a n 2 := fCoeff_pos (by decide)
  have hf3 : fCoeff n 3 = a n 3 := fCoeff_pos (by decide)
  simp only [hCoeff_one, hCoeff_two, hCoeff_three, hf1, hf2, hf3, defectTwoPoly]
  push_cast
  rw [a_one_closed_rat n, a_two_closed_rat n, a_three_closed_rat n]
  ring

/-- The quadratic-in-disguise decomposition used to bound `phi` on `[2,25]`. -/
private theorem defectTwoPoly_decomp (n : Rat) :
    defectTwoPoly n =
      2 * n ^ 4 * (-n ^ 2 + 27 * n - 42) + 49 * n ^ 3 - 14 * n ^ 2 - n + 2 := by
  unfold defectTwoPoly
  ring

theorem defect_two_poly_pos_of_le_twenty_five {n : Nat} (hn : 2 <= n) (hupper : n <= 25) :
    0 < defectTwoPoly (n : Rat) := by
  interval_cases n <;> norm_num [defectTwoPoly]

theorem defect_two_poly_neg_of_twenty_six_le {n : Nat} (hn : 26 <= n) :
    defectTwoPoly (n : Rat) < 0 := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hn
  subst ht
  have hcast : ((26 + t : Nat) : Rat) = 26 + (t : Rat) := by push_cast; ring
  rw [hcast]
  have hexpand : defectTwoPoly (26 + (t : Rat)) =
      -(2 * (t : Rat) ^ 6 + 258 * (t : Rat) ^ 5 + 13344 * (t : Rat) ^ 4 +
          346687 * (t : Rat) ^ 3 + 4555136 * (t : Rat) ^ 2 +
          24999885 * (t : Rat) + 13771496) := by
    unfold defectTwoPoly
    ring
  rw [hexpand]
  have ht0 : (0 : Rat) <= (t : Rat) := by positivity
  have hpos : (0 : Rat) <
      2 * (t : Rat) ^ 6 + 258 * (t : Rat) ^ 5 + 13344 * (t : Rat) ^ 4 +
          346687 * (t : Rat) ^ 3 + 4555136 * (t : Rat) ^ 2 +
          24999885 * (t : Rat) + 13771496 := by positivity
  linarith

/-- Gap positive (strict) for `2 <= n <= 25`. -/
theorem defect_two_gap_pos {n : Nat} (hn : 2 <= n) (hupper : n <= 25) :
    (hCoeff n 1 * hCoeff n 3 : Int) < (hCoeff n 2 * hCoeff n 2 : Int) := by
  have hid := defect_two_identity n
  have hpoly := defect_two_poly_pos_of_le_twenty_five hn hupper
  have hn2 : (2 : Rat) <= (n : Rat) := by exact_mod_cast hn
  have hfactor_pos : (0 : Rat) < (n : Rat) ^ 2 * ((n : Rat) - 1) / 16 := by
    have hsq : (0 : Rat) < (n : Rat) ^ 2 := by positivity
    have hnm1 : (0 : Rat) < (n : Rat) - 1 := by linarith
    positivity
  have hdiff_pos :
      (0 : Rat) <
        ((hCoeff n 2 * hCoeff n 2 : Int) - (hCoeff n 1 * hCoeff n 3 : Int) : Rat) := by
    rw [hid]
    exact mul_pos hfactor_pos hpoly
  exact_mod_cast (sub_pos.mp hdiff_pos)

/-- Gap negative (strict) for `n >= 26`: `h_2^2 < h_1 h_3`. -/
theorem defect_two_gap_neg {n : Nat} (hn : 26 <= n) :
    (hCoeff n 2 * hCoeff n 2 : Int) < (hCoeff n 1 * hCoeff n 3 : Int) := by
  have hid := defect_two_identity n
  have hpoly := defect_two_poly_neg_of_twenty_six_le hn
  have hn1 : (1 : Rat) <= (n : Rat) := by
    have : (26 : Rat) <= (n : Rat) := by exact_mod_cast hn
    linarith
  have hfactor_pos : (0 : Rat) < (n : Rat) ^ 2 * ((n : Rat) - 1) / 16 := by
    have hsq : (0 : Rat) < (n : Rat) ^ 2 := by
      have : (0 : Rat) < (n : Rat) := by linarith
      positivity
    have hnm1 : (0 : Rat) < (n : Rat) - 1 := by
      have : (26 : Rat) <= (n : Rat) := by exact_mod_cast hn
      linarith
    positivity
  have hdiff_neg :
      ((hCoeff n 2 * hCoeff n 2 : Int) - (hCoeff n 1 * hCoeff n 3 : Int) : Rat) < 0 := by
    rw [hid]
    exact mul_neg_of_pos_of_neg hfactor_pos hpoly
  exact_mod_cast (sub_neg.mp hdiff_neg)

/-- Classification: `h_2^2 >= h_1 h_3` (in `Nat`) iff `n <= 25`, for `n >= 1`.
At `n = 1` the two sides agree (both zero); for `2 <= n <= 25` the left side
is strictly larger; for `n >= 26` the inequality fails. -/
theorem defect_two_nonneg_iff {n : Nat} (hn : 1 <= n) :
    (hCoeff n 2 * hCoeff n 2 >= hCoeff n 1 * hCoeff n 3) <-> n <= 25 := by
  constructor
  · intro hge
    by_contra hgt
    have hn26 : 26 <= n := by omega
    have hlt := defect_two_gap_neg hn26
    have hge' : (hCoeff n 1 * hCoeff n 3 : Int) <= (hCoeff n 2 * hCoeff n 2 : Int) := by
      exact_mod_cast hge
    exact absurd hge' (not_le.mpr hlt)
  · intro hupper
    by_cases hn1 : n = 1
    · subst hn1
      native_decide
    · have hn2 : 2 <= n := by omega
      have hlt := defect_two_gap_pos hn2 hupper
      have : (hCoeff n 1 * hCoeff n 3 : Int) <= (hCoeff n 2 * hCoeff n 2 : Int) :=
        le_of_lt hlt
      exact_mod_cast this

end ThetaNNNOne
