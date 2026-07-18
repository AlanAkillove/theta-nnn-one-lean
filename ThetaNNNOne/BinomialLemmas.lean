import ThetaNNNOne.Basic

/-!
# Binomial helper lemmas

This file is deliberately small for the first milestone.  Later stages should
collect the ratio, support, and positivity lemmas needed for the synchronized
core proof here.
-/

namespace ThetaNNNOne

@[simp] theorem a_eq_choose (n k : Nat) :
    a n k = Nat.choose n (k + 1) := rfl

@[simp] theorem a_zero_right (n : Nat) :
    a n 0 = n := by
  simp [a]

/-- The first nontrivial `a` coefficient is the triangular number. -/
theorem a_one_closed (n : Nat) : a n 1 = n * (n - 1) / 2 := by
  simpa [a] using Nat.choose_two_right n

/-- Cleared-denominator form of `a_1 = binom(n,2)`. -/
theorem two_mul_a_one (n : Nat) :
    2 * a n 1 = a n 0 * (n - 1) := by
  simpa [a, Nat.mul_comm] using Nat.choose_succ_right_eq n 1

/-- Cleared-denominator form of `a_2 = binom(n,3)`. -/
theorem three_mul_a_two (n : Nat) :
    3 * a n 2 = a n 1 * (n - 2) := by
  simpa [a, Nat.mul_comm] using Nat.choose_succ_right_eq n 2

/-- Cleared-denominator form of `a_3 = binom(n,4)`. -/
theorem four_mul_a_three (n : Nat) :
    4 * a n 3 = a n 2 * (n - 3) := by
  simpa [a, Nat.mul_comm] using Nat.choose_succ_right_eq n 3

/-- Cleared-denominator form of `a_4 = binom(n,5)`. -/
theorem five_mul_a_four (n : Nat) :
    5 * a n 4 = a n 3 * (n - 4) := by
  simpa [a, Nat.mul_comm] using Nat.choose_succ_right_eq n 4

/-- Cleared-denominator form of `a_5 = binom(n,6)`. -/
theorem six_mul_a_five (n : Nat) :
    6 * a n 5 = a n 4 * (n - 5) := by
  simpa [a, Nat.mul_comm] using Nat.choose_succ_right_eq n 5

/-- Pascal recursion for the coefficient family away from its left endpoint. -/
theorem a_succ_succ (n k : Nat) :
    a (n + 1) (k + 1) = a n k + a n (k + 1) := by
  rfl

/-- The left endpoint of `a` is the first nonzero binomial coefficient. -/
theorem a_succ_zero (n : Nat) : a (n + 1) 0 = n + 1 := by
  simp [a]

/-- The coefficient immediately after the left endpoint is a Pascal sum. -/
theorem a_succ_one (n : Nat) : a (n + 1) 1 = n + a n 1 := by
  simpa using a_succ_succ n 0

theorem a_adjacent_minor (n r k : Nat) (hrk : r <= k) :
    a n (r + 1) * a n k >= a n r * a n (k + 1) := by
  exact Nat.choose_adjacent_minor n (r + 1) (k + 1) (Nat.succ_le_succ hrk)

theorem fCoeff_adjacent_minor (n i k : Nat) (hi : 1 <= i) (hik : i < k) :
    fCoeff n ((k + 1) - i) * fCoeff n k >=
      fCoeff n (k - i) * fCoeff n (k + 1) := by
  have hrewrite : (k + 1) - i = (k - i) + 1 := by omega
  rw [hrewrite, fCoeff_eq_a_of_one_le (by omega),
    fCoeff_eq_a_of_one_le (by omega), fCoeff_eq_a_of_one_le (by omega),
    fCoeff_eq_a_of_one_le (by omega)]
  exact a_adjacent_minor n (k - i) k (by omega)

end ThetaNNNOne
