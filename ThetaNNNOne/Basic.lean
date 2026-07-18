import Mathlib.Data.Nat.Choose.Basic

/-!
# Basic conventions for `Theta(n,n,n,1)`

This file contains the coefficient-level conventions used by the Lean
formalization.  The graph and matroid layer is intentionally out of scope for
the first milestone.
-/

namespace Nat

@[simp] theorem choose_one : forall n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by
      simp [choose, choose_one n]
      rw [Nat.add_comm]

/-- A coarse adjacent upper bound used as the left boundary of the minor proof. -/
theorem choose_succ_le_mul_choose : forall n k : Nat,
    choose n (k + 1) <= n * choose n k
  | 0, k => by simp [choose]
  | n + 1, 0 => by simp [choose, Nat.add_comm]
  | n + 1, k + 1 => by
      rw [choose_succ_succ n (k + 1), choose_succ_succ n k]
      calc
        choose n (k + 1) + choose n (k + 2) <=
            choose n (k + 1) + n * choose n (k + 1) :=
          Nat.add_le_add_left (choose_succ_le_mul_choose n (k + 1)) _
        _ = (n + 1) * choose n (k + 1) := by
          rw [Nat.add_mul]
          ac_rfl
        _ <= (n + 1) * (choose n k + choose n (k + 1)) :=
          Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

/-- Ordered adjacent minors of every Pascal row are nonnegative. -/
theorem choose_adjacent_minor : forall n r k : Nat, r <= k ->
    choose n (r + 1) * choose n k >= choose n r * choose n (k + 1)
  | 0, r, k, _ => by simp [choose]
  | n + 1, r, k, hrk => by
      by_cases heq : r = k
      · subst k
        exact Nat.le_of_eq (Nat.mul_comm _ _)
      · have hlt : r < k := Nat.lt_of_le_of_ne hrk heq
        cases r with
        | zero =>
            simpa [choose, choose_one, Nat.add_comm] using
              choose_succ_le_mul_choose (n + 1) k
        | succ r =>
            cases k with
            | zero => omega
            | succ k =>
                have hrk' : r < k := Nat.lt_of_succ_lt_succ hlt
                have h1 := choose_adjacent_minor n r k (Nat.le_of_lt hrk')
                have h2 := choose_adjacent_minor n r (k + 1)
                  (Nat.le_trans (Nat.le_of_lt hrk') (Nat.le_succ _))
                have h3 := choose_adjacent_minor n (r + 1) k
                  (Nat.succ_le_of_lt hrk')
                have h4 := choose_adjacent_minor n (r + 1) (k + 1)
                  (Nat.succ_le_succ (Nat.le_of_lt hrk'))
                have hsum := Nat.add_le_add (Nat.add_le_add h1 h2)
                  (Nat.add_le_add h3 h4)
                rw [choose_succ_succ n (r + 1), choose_succ_succ n k,
                  choose_succ_succ n r, choose_succ_succ n (k + 1)]
                calc
                  (choose n (r + 1) + choose n (r + 2)) *
                      (choose n k + choose n (k + 1)) =
                    (choose n (r + 1) * choose n k +
                      choose n (r + 1) * choose n (k + 1)) +
                    (choose n (r + 2) * choose n k +
                      choose n (r + 2) * choose n (k + 1)) := by
                        simp [Nat.add_mul, Nat.mul_add]
                        ac_rfl
                  _ >=
                    (choose n r * choose n (k + 1) +
                      choose n r * choose n (k + 2)) +
                    (choose n (r + 1) * choose n (k + 1) +
                      choose n (r + 1) * choose n (k + 2)) := hsum
                  _ =
                    (choose n r + choose n (r + 1)) *
                      (choose n (k + 1) + choose n (k + 2)) := by
                        simp [Nat.add_mul, Nat.mul_add]
                        ac_rfl

end Nat

namespace ThetaNNNOne

/-- The coefficient family `a_k = Nat.choose n (k+1)` from the paper. -/
def a (n k : Nat) : Nat :=
  Nat.choose n (k + 1)

/--
The coefficient of `y^k` in
`f(y) = ((1 + y)^n - 1 - n y) / y`.

The public `a` function follows the paper's formula, but `f` has no constant
term, so `fCoeff n 0 = 0` and `fCoeff n k = a n k` for `k > 0`.
-/
def fCoeff (n k : Nat) : Nat :=
  if k = 0 then 0 else a n k

@[simp] theorem fCoeff_zero (n : Nat) : fCoeff n 0 = 0 := by
  simp [fCoeff]

@[simp] theorem fCoeff_pos {n k : Nat} (hk : k ≠ 0) :
    fCoeff n k = a n k := by
  simp [fCoeff, hk]

theorem fCoeff_succ (n k : Nat) :
    fCoeff n (k + 1) = a n (k + 1) := by
  simp [fCoeff]

theorem fCoeff_eq_a_of_one_le {n k : Nat} (h : 1 <= k) : fCoeff n k = a n k := by
  exact fCoeff_pos (by omega)

theorem a_eq_zero_of_lt {n k : Nat} (h : n < k + 1) : a n k = 0 := by
  exact Nat.choose_eq_zero_of_lt h

theorem fCoeff_eq_zero_of_lt {n k : Nat} (h : n < k + 1) : fCoeff n k = 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp [fCoeff, hk, a_eq_zero_of_lt h]

theorem fCoeff_at_row_end {n : Nat} (hn : 2 <= n) :
    fCoeff n (n - 1) = 1 := by
  rw [fCoeff_pos (Nat.sub_ne_zero_of_lt (by omega))]
  simp [a, show n - 1 + 1 = n by omega]

theorem fCoeff_after_row_end (n : Nat) : fCoeff n n = 0 := by
  exact fCoeff_eq_zero_of_lt (by omega)

theorem a_pos {n k : Nat} (h : k + 1 <= n) : 0 < a n k := by
  exact Nat.choose_pos h

theorem a_eq_zero_iff {n k : Nat} : a n k = 0 <-> n < k + 1 := by
  constructor
  · intro h
    cases Nat.lt_or_ge n (k + 1) with
    | inl hlt => exact hlt
    | inr hle => exact False.elim ((Nat.ne_of_gt (a_pos hle)) h)
  · intro h
    exact a_eq_zero_of_lt h

theorem fCoeff_positive {n k : Nat} (hk : k = 0 -> False) (hsupport : k + 1 <= n) :
    0 < fCoeff n k := by
  unfold fCoeff
  split
  · rename_i h
    exact False.elim (hk h)
  · exact a_pos hsupport

end ThetaNNNOne
