import ThetaNNNOne.Relations

/-!
# Termwise reduction for the convolution comparison

This file isolates the finite-sum bookkeeping behind the manuscript's proof of
`c_{k+1} a_k >= c_k a_{k+1}`.  The remaining input is an adjacent binomial
minor inequality for each summand.
-/

namespace ThetaNNNOne

private theorem list_sum_le_of_pointwise (xs : List Nat) (lhs rhs : Nat -> Nat)
    (h : forall x, x ∈ xs -> lhs x <= rhs x) :
    (xs.map lhs).sum <= (xs.map rhs).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x (by simp))
        (ih (fun y hy => h y (by simp [hy])))

private theorem list_sum_map_mul_right (xs : List Nat) (f : Nat -> Nat) (a : Nat) :
    (xs.map f).sum * a = (xs.map fun x => f x * a).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.add_mul, ih]

private theorem c_succ_eq_prefix (n k : Nat) :
    c n (k + 1) =
      ((List.range (k + 1)).map fun i =>
        fCoeff n i * fCoeff n ((k + 1) - i)).sum := by
  unfold c
  rw [show (k + 1) + 1 = Nat.succ (k + 1) by omega, List.range_succ,
    List.map_append, List.sum_append]
  simp

theorem convolution_comparison_of_pointwise (n k : Nat)
    (h : forall i, i < k + 1 ->
      (fCoeff n i * fCoeff n ((k + 1) - i)) * fCoeff n k >=
        (fCoeff n i * fCoeff n (k - i)) * fCoeff n (k + 1)) :
    c n (k + 1) * fCoeff n k >= c n k * fCoeff n (k + 1) := by
  rw [c_succ_eq_prefix]
  rw [list_sum_map_mul_right]
  unfold c
  rw [list_sum_map_mul_right]
  apply list_sum_le_of_pointwise
  intro i hi
  exact h i (List.mem_range.mp hi)

theorem convolution_comparison_of_adjacent_minors (n k : Nat)
    (h : forall i, i < k + 1 ->
      fCoeff n ((k + 1) - i) * fCoeff n k >=
        fCoeff n (k - i) * fCoeff n (k + 1)) :
    c n (k + 1) * fCoeff n k >= c n k * fCoeff n (k + 1) := by
  apply convolution_comparison_of_pointwise
  intro i hi
  have hmul := Nat.mul_le_mul_left (fCoeff n i) (h i hi)
  calc
    (fCoeff n i * fCoeff n (k - i)) * fCoeff n (k + 1) =
      fCoeff n i * (fCoeff n (k - i) * fCoeff n (k + 1)) := by ac_rfl
    _ <= fCoeff n i * (fCoeff n ((k + 1) - i) * fCoeff n k) := hmul
    _ = (fCoeff n i * fCoeff n ((k + 1) - i)) * fCoeff n k := by ac_rfl

theorem convolution_comparison_of_interior_adjacent_minors (n k : Nat)
    (h : forall i, 1 <= i -> i < k ->
      fCoeff n ((k + 1) - i) * fCoeff n k >=
        fCoeff n (k - i) * fCoeff n (k + 1)) :
    c n (k + 1) * fCoeff n k >= c n k * fCoeff n (k + 1) := by
  apply convolution_comparison_of_adjacent_minors
  intro i hi
  by_cases hi_zero : i = 0
  · subst i
    simp only [Nat.sub_zero]
    exact Nat.le_of_eq (Nat.mul_comm _ _)
  · by_cases hi_interior : i < k
    · exact h i (by omega) hi_interior
    · have hle : i <= k := Nat.le_of_lt_succ hi
      have heq : i = k := Nat.le_antisymm hle (Nat.le_of_not_gt hi_interior)
      subst i
      simp

theorem convolution_comparison_all (n k : Nat) :
    c n (k + 1) * fCoeff n k >= c n k * fCoeff n (k + 1) := by
  apply convolution_comparison_of_interior_adjacent_minors
  intro i hi hik
  exact fCoeff_adjacent_minor n i k hi hik

end ThetaNNNOne
