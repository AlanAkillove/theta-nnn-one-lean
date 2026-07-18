import ThetaNNNOne.PolynomialBounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith

namespace ThetaNNNOne

/-- The central binomial coefficient dominates every coefficient in row `2n`. -/
theorem choose_two_mul_le_central (n r : Nat) :
    Nat.choose (2 * n) r <= Nat.choose (2 * n) n := by
  simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.choose_le_centralBinom r n

theorem choose_two_mul_two_closed (n : Nat) :
    Nat.choose (2 * n) 2 = n * (2 * n - 1) := by
  rw [Nat.choose_two_right]
  have hrewrite : (2 * n) * (2 * n - 1) = 2 * (n * (2 * n - 1)) := by ring
  rw [hrewrite]
  omega

theorem choose_two_mul_three_rat (n : Nat) :
    (Nat.choose (2 * n) 3 : Rat) =
      ((n * (2 * n - 1) * (2 * n - 2) : Nat) : Rat) / 3 := by
  have hrecNat := Nat.choose_succ_right_eq (2 * n) 2
  have hrec :
      (Nat.choose (2 * n) 3 : Rat) * 3 =
        ((n * (2 * n - 1) * (2 * n - 2) : Nat) : Rat) := by
    have hrecCast :
        (Nat.choose (2 * n) 3 : Rat) * 3 =
          (Nat.choose (2 * n) 2 : Rat) * ((2 * n - 2 : Nat) : Rat) := by
      exact_mod_cast hrecNat
    rw [choose_two_mul_two_closed] at hrecCast
    simpa [Nat.cast_mul] using hrecCast
  linarith

theorem choose_two_mul_three_lower_rat {n : Nat} (hn : 3 <= n) :
    (n : Rat) * (2 * (n : Rat) - 1) * (2 * (n : Rat) - 2) / 3 <=
      (Nat.choose (2 * n) n : Rat) := by
  have hcentralNat : Nat.choose (2 * n) 3 <= Nat.choose (2 * n) n :=
    choose_two_mul_le_central n 3
  have hcentral :
      (Nat.choose (2 * n) 3 : Rat) <= (Nat.choose (2 * n) n : Rat) := by
    exact_mod_cast hcentralNat
  rw [choose_two_mul_three_rat] at hcentral
  have hsub1 : ((2 * n - 1 : Nat) : Rat) = 2 * (n : Rat) - 1 := by
    have hsub1Int : ((2 * n - 1 : Nat) : Int) = 2 * (n : Int) - 1 := by omega
    exact_mod_cast hsub1Int
  have hsub2 : ((2 * n - 2 : Nat) : Rat) = 2 * (n : Rat) - 2 := by
    have hsub2Int : ((2 * n - 2 : Nat) : Int) = 2 * (n : Int) - 2 := by omega
    exact_mod_cast hsub2Int
  simpa [Nat.cast_mul, hsub1, hsub2, mul_assoc] using hcentral

theorem choose_two_mul_four_rat (n : Nat) :
    (Nat.choose (2 * n) 4 : Rat) =
      ((n * (2 * n - 1) * (2 * n - 2) * (2 * n - 3) : Nat) : Rat) / 12 := by
  have hrecNat := Nat.choose_succ_right_eq (2 * n) 3
  have hrec :
      (Nat.choose (2 * n) 4 : Rat) * 4 =
        ((n * (2 * n - 1) * (2 * n - 2) * (2 * n - 3) : Nat) : Rat) / 3 := by
    have hrecCast :
        (Nat.choose (2 * n) 4 : Rat) * 4 =
          (Nat.choose (2 * n) 3 : Rat) * ((2 * n - 3 : Nat) : Rat) := by
      exact_mod_cast hrecNat
    rw [choose_two_mul_three_rat] at hrecCast
    rw [hrecCast]
    simp [Nat.cast_mul]
    ring
  linarith

theorem choose_two_mul_four_lower_rat {n : Nat} (hn : 4 <= n) :
    (n : Rat) * (2 * (n : Rat) - 1) * (2 * (n : Rat) - 2) *
        (2 * (n : Rat) - 3) / 12 <=
      (Nat.choose (2 * n) n : Rat) := by
  have hcentralNat : Nat.choose (2 * n) 4 <= Nat.choose (2 * n) n :=
    choose_two_mul_le_central n 4
  have hcentral :
      (Nat.choose (2 * n) 4 : Rat) <= (Nat.choose (2 * n) n : Rat) := by
    exact_mod_cast hcentralNat
  rw [choose_two_mul_four_rat] at hcentral
  have hsub1 : ((2 * n - 1 : Nat) : Rat) = 2 * (n : Rat) - 1 := by
    have hsub1Int : ((2 * n - 1 : Nat) : Int) = 2 * (n : Int) - 1 := by omega
    exact_mod_cast hsub1Int
  have hsub2 : ((2 * n - 2 : Nat) : Rat) = 2 * (n : Rat) - 2 := by
    have hsub2Int : ((2 * n - 2 : Nat) : Int) = 2 * (n : Int) - 2 := by omega
    exact_mod_cast hsub2Int
  have hsub3 : ((2 * n - 3 : Nat) : Rat) = 2 * (n : Rat) - 3 := by
    have hsub3Int : ((2 * n - 3 : Nat) : Int) = 2 * (n : Int) - 3 := by omega
    exact_mod_cast hsub3Int
  simpa [Nat.cast_mul, hsub1, hsub2, hsub3, mul_assoc] using hcentral

/--
The first transition-boundary numerator is nonnegative after replacing
`C = binom(2n,n)` by the lower bound `binom(2n,4)`.
-/
theorem boundaryVFirstNumerator_nonneg_rat {n : Nat} (hn : 4 <= n) :
    0 <= (4 * (n : Rat) + 2) * (Nat.choose (2 * n) n : Rat) -
      ((n : Rat) ^ 5 - 2 * (n : Rat) ^ 4 - 9 * (n : Rat) ^ 3 -
        2 * (n : Rat) ^ 2 + 8 * (n : Rat) + 4) := by
  have hcentral := choose_two_mul_four_lower_rat hn
  have hmul :
      (4 * (n : Rat) + 2) *
          ((n : Rat) * (2 * (n : Rat) - 1) * (2 * (n : Rat) - 2) *
            (2 * (n : Rat) - 3) / 12) <=
        (4 * (n : Rat) + 2) * (Nat.choose (2 * n) n : Rat) := by
    exact mul_le_mul_of_nonneg_left hcentral (by positivity)
  have hpoly := manuscript_boundaryVFirstQuartic_positive hn
  have hpolyRat :
      0 < 5 * (n : Rat) ^ 4 - 9 * (n : Rat) ^ 3 +
        28 * (n : Rat) ^ 2 + 39 * (n : Rat) + 12 := by
    exact_mod_cast hpoly
  have hnminus : 0 <= (n : Rat) - 1 := by
    have hn1 : (1 : Rat) <= n := by exact_mod_cast (show 1 <= n by omega)
    linarith
  have hprod :
      0 <= ((n : Rat) - 1) *
        (5 * (n : Rat) ^ 4 - 9 * (n : Rat) ^ 3 +
          28 * (n : Rat) ^ 2 + 39 * (n : Rat) + 12) :=
    mul_nonneg hnminus (le_of_lt hpolyRat)
  have hlower :
      0 <= (4 * (n : Rat) + 2) *
          ((n : Rat) * (2 * (n : Rat) - 1) * (2 * (n : Rat) - 2) *
            (2 * (n : Rat) - 3) / 12) -
        ((n : Rat) ^ 5 - 2 * (n : Rat) ^ 4 - 9 * (n : Rat) ^ 3 -
          2 * (n : Rat) ^ 2 + 8 * (n : Rat) + 4) := by
    have hscaled :
        0 <= 3 * ((4 * (n : Rat) + 2) *
          ((n : Rat) * (2 * (n : Rat) - 1) * (2 * (n : Rat) - 2) *
            (2 * (n : Rat) - 3) / 12) -
        ((n : Rat) ^ 5 - 2 * (n : Rat) ^ 4 - 9 * (n : Rat) ^ 3 -
          2 * (n : Rat) ^ 2 + 8 * (n : Rat) + 4)) := by
      nlinarith
    nlinarith
  linarith

/--
The second transition-boundary numerator is nonnegative after replacing
`C = binom(2n,n)` by the lower bound `binom(2n,3)`.
-/
theorem boundaryVSecondNumerator_nonneg_rat {n : Nat} (hn : 3 <= n) :
    0 <= (2 * (n : Rat) + 1) * (Nat.choose (2 * n) n : Rat) -
      ((n : Rat) ^ 4 - (n : Rat) ^ 3 - 6 * (n : Rat) ^ 2 -
        2 * (n : Rat) + 2) := by
  have hcentral := choose_two_mul_three_lower_rat hn
  have hmul :
      (2 * (n : Rat) + 1) *
          ((n : Rat) * (2 * (n : Rat) - 1) * (2 * (n : Rat) - 2) / 3) <=
        (2 * (n : Rat) + 1) * (Nat.choose (2 * n) n : Rat) := by
    exact mul_le_mul_of_nonneg_left hcentral (by positivity)
  have hpoly := manuscript_boundaryVSecondQuartic_positive hn
  have hpolyRat :
      0 < 5 * (n : Rat) ^ 4 - 5 * (n : Rat) ^ 3 +
        16 * (n : Rat) ^ 2 + 8 * (n : Rat) - 6 := by
    exact_mod_cast hpoly
  have hlower :
      0 <= (2 * (n : Rat) + 1) *
          ((n : Rat) * (2 * (n : Rat) - 1) * (2 * (n : Rat) - 2) / 3) -
        ((n : Rat) ^ 4 - (n : Rat) ^ 3 - 6 * (n : Rat) ^ 2 -
          2 * (n : Rat) + 2) := by
    have hscaled :
        0 <= 3 * ((2 * (n : Rat) + 1) *
          ((n : Rat) * (2 * (n : Rat) - 1) * (2 * (n : Rat) - 2) / 3) -
        ((n : Rat) ^ 4 - (n : Rat) ^ 3 - 6 * (n : Rat) ^ 2 -
          2 * (n : Rat) + 2)) := by
      linarith
    linarith
  linarith

/--
The third transition-boundary numerator is nonnegative after replacing
`C = binom(2n,n)` by the lower bound `binom(2n,2)`.
-/
theorem boundaryVThirdNumerator_nonneg {n : Nat} (hn : 3 <= n) :
    0 <= (2 * (n : Int) + 1) * (Nat.choose (2 * n) n : Int) -
      ((n : Int) ^ 3 + (n : Int) ^ 2 - 4 * (n : Int) - 4) := by
  have hcentralNat : Nat.choose (2 * n) 2 <= Nat.choose (2 * n) n :=
    choose_two_mul_le_central n 2
  have hcentral :
      (n : Int) * (2 * (n : Int) - 1) <= (Nat.choose (2 * n) n : Int) := by
    have hcentral' :
        ((n * (2 * n - 1) : Nat) : Int) <= (Nat.choose (2 * n) n : Int) := by
      simpa [choose_two_mul_two_closed] using (show
      (Nat.choose (2 * n) 2 : Int) <= (Nat.choose (2 * n) n : Int) by
        exact_mod_cast hcentralNat)
    have hcast : ((n * (2 * n - 1) : Nat) : Int) =
        (n : Int) * (2 * (n : Int) - 1) := by
      have hsub : ((2 * n - 1 : Nat) : Int) = 2 * (n : Int) - 1 := by omega
      rw [Nat.cast_mul, hsub]
    simpa [hcast] using hcentral'
  have hmul :
      (2 * (n : Int) + 1) * ((n : Int) * (2 * (n : Int) - 1)) <=
        (2 * (n : Int) + 1) * (Nat.choose (2 * n) n : Int) := by
    exact mul_le_mul_of_nonneg_left hcentral (by omega)
  have hpoly := manuscript_boundaryVThirdCubic_positive hn
  have hlower :
      0 <= (2 * (n : Int) + 1) * ((n : Int) * (2 * (n : Int) - 1)) -
        ((n : Int) ^ 3 + (n : Int) ^ 2 - 4 * (n : Int) - 4) := by
    linarith
  linarith

theorem boundaryVThirdNumerator_nonneg_rat {n : Nat} (hn : 3 <= n) :
    0 <= (2 * (n : Rat) + 1) * (Nat.choose (2 * n) n : Rat) -
      ((n : Rat) ^ 3 + (n : Rat) ^ 2 - 4 * (n : Rat) - 4) := by
  have hcentral := boundaryVThirdNumerator_nonneg hn
  exact_mod_cast hcentral

end ThetaNNNOne
