import ThetaNNNOne.SecondCross
import Mathlib.Tactic.Linarith

/-!
# List-level interfaces for the binomial convolution tail

This file keeps the reindexing needed for the manuscript's Vandermonde tail in
the existing light-import coefficient model.
-/

namespace ThetaNNNOne

/-- Coefficient convolution of two zero-extended natural sequences. -/
def coefficientConvolution (x y : Nat -> Nat) (q : Nat) : Nat :=
  ((List.range (q + 1)).map (fun i => x i * y (q - i))).sum

private theorem sum_map_add (l : List Nat) (f g : Nat -> Nat) :
    (l.map (fun i => f i + g i)).sum =
      (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

private theorem sum_map_le_sum_map (l : List Nat) (f g : Nat -> Nat)
    (h : forall i, i ∈ l -> f i <= g i) :
    (l.map f).sum <= (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h i (by simp)) (ih (by
        intro j hj
        exact h j (by simp [hj])))

theorem fCoeff_le_choose_succ (n k : Nat) :
    fCoeff n k <= Nat.choose n (k + 1) := by
  by_cases hk : k = 0
  · subst k
    simp
  · simp [fCoeff, hk, a]

/-- The full binomial convolution occurring in Vandermonde's identity. -/
def binomialConvolution (n q : Nat) : Nat :=
  coefficientConvolution (Nat.choose n) (Nat.choose n) q

theorem coefficientConvolution_add_left (x y z : Nat -> Nat) (q : Nat) :
    coefficientConvolution (fun i => x i + y i) z q =
      coefficientConvolution x z q + coefficientConvolution y z q := by
  unfold coefficientConvolution
  simpa only [Nat.add_mul] using
    sum_map_add (List.range (q + 1))
      (fun i => x i * z (q - i)) (fun i => y i * z (q - i))

theorem coefficientConvolution_add_right (x y z : Nat -> Nat) (q : Nat) :
    coefficientConvolution x (fun i => y i + z i) q =
      coefficientConvolution x y q + coefficientConvolution x z q := by
  unfold coefficientConvolution
  simpa only [Nat.mul_add] using
    sum_map_add (List.range (q + 1))
      (fun i => x i * y (q - i)) (fun i => x i * z (q - i))

/-- Shifting the right sequence moves the convolution degree by one. -/
theorem coefficientConvolution_right_prev (x y : Nat -> Nat) (q : Nat) :
    coefficientConvolution x (prevCoeff y) (q + 1) =
      coefficientConvolution x y q := by
  unfold coefficientConvolution
  rw [show q + 1 + 1 = (q + 1) + 1 by omega,
    (List.range_succ : List.range ((q + 1) + 1) = List.range (q + 1) ++ [q + 1])]
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    List.map_nil, List.sum_nil, Nat.sub_self, prevCoeff_zero, Nat.mul_zero, Nat.add_zero]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have hlt : i < q + 1 := List.mem_range.mp hi
  have hshift : q + 1 - i = (q - i) + 1 := by omega
  rw [hshift]
  rfl

/-- Shifting the left sequence moves the convolution degree by one. -/
theorem coefficientConvolution_left_prev (x y : Nat -> Nat) (q : Nat) :
    coefficientConvolution (prevCoeff x) y (q + 1) =
      coefficientConvolution x y q := by
  unfold coefficientConvolution
  rw [show q + 1 + 1 = (q + 1) + 1 by omega,
    (List.range_succ_eq_map :
      List.range ((q + 1) + 1) = 0 :: (List.range (q + 1)).map Nat.succ)]
  simp only [List.map_cons, List.sum_cons, prevCoeff_zero, Nat.zero_mul, Nat.zero_add]
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have hlt : i < q + 1 := List.mem_range.mp hi
  have hshift : q + 1 - (i + 1) = q - i := by omega
  simp only [Function.comp_apply, prevCoeff_succ]
  rw [hshift]

/-- Two simultaneous left shifts lower the convolution degree by two. -/
theorem coefficientConvolution_prev_prev (x y : Nat -> Nat) (q : Nat) :
    coefficientConvolution (prevCoeff x) (prevCoeff y) (q + 2) =
      coefficientConvolution x y q := by
  rw [show q + 2 = (q + 1) + 1 by omega,
    coefficientConvolution_left_prev,
    coefficientConvolution_right_prev]

/-- Pascal's rule induces the three-term recurrence for a squared row convolution. -/
theorem binomialConvolution_succ_recurrence (n q : Nat) :
    binomialConvolution (n + 1) (q + 2) =
      binomialConvolution n (q + 2) + 2 * binomialConvolution n (q + 1) +
        binomialConvolution n q := by
  have hrow : Nat.choose (n + 1) =
      fun i => Nat.choose n i + prevCoeff (Nat.choose n) i := by
    funext i
    cases i with
    | zero => simp [prevCoeff]
    | succ i =>
        simpa [prevCoeff, Nat.add_comm] using Nat.choose_succ_succ n i
  unfold binomialConvolution
  rw [hrow, coefficientConvolution_add_left,
    coefficientConvolution_add_right, coefficientConvolution_add_right,
    coefficientConvolution_right_prev (q := q + 1),
    coefficientConvolution_left_prev (q := q + 1),
    coefficientConvolution_prev_prev]
  omega

/-- The same three-term recurrence on the target doubled Pascal row. -/
theorem choose_double_succ_recurrence (n q : Nat) :
    Nat.choose (2 * (n + 1)) (q + 2) =
      Nat.choose (2 * n) (q + 2) + 2 * Nat.choose (2 * n) (q + 1) +
        Nat.choose (2 * n) q := by
  have hrow : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  rw [hrow, Nat.choose_succ_succ (2 * n + 1) (q + 1),
    Nat.choose_succ_succ (2 * n) q,
    Nat.choose_succ_succ (2 * n) (q + 1)]
  simp only [Nat.succ_eq_add_one]
  have hq : q + 1 + 1 = q + 2 := by omega
  rw [hq]
  omega

/-- Vandermonde's identity for the zero Pascal row. -/
theorem binomialConvolution_zero_row (q : Nat) :
    binomialConvolution 0 q = Nat.choose 0 q := by
  cases q with
  | zero => simp [binomialConvolution, coefficientConvolution]
  | succ q =>
      unfold binomialConvolution coefficientConvolution
      simp only [Nat.choose_zero_succ]
      have hmap :
          (List.range (q + 1 + 1)).map
              (fun i => Nat.choose 0 i * Nat.choose 0 (q + 1 - i)) =
            (List.range (q + 1 + 1)).map (fun _ => 0) := by
        apply List.map_congr_left
        intro i hi
        cases i with
        | zero => simp
        | succ i => simp
      rw [hmap]
      induction List.range (q + 1 + 1) with
      | nil => rfl
      | cons i l ih => simp [ih]

/-- List-level Vandermonde identity, proved from Pascal's recurrence. -/
theorem binomialConvolution_eq_choose (n q : Nat) :
    binomialConvolution n q = Nat.choose (2 * n) q := by
  induction n generalizing q with
  | zero => exact binomialConvolution_zero_row q
  | succ n ih =>
      cases q with
      | zero => simp [binomialConvolution, coefficientConvolution]
      | succ q =>
          cases q with
          | zero =>
              change Nat.choose (n + 1) 0 * Nat.choose (n + 1) (1 - 0) +
                  (Nat.choose (n + 1) 1 * Nat.choose (n + 1) (1 - 1) + 0) =
                    Nat.choose (2 * (n + 1)) 1
              simp [Nat.two_mul]
          | succ q =>
              rw [binomialConvolution_succ_recurrence,
                choose_double_succ_recurrence,
                ih (q + 2), ih (q + 1), ih q]

@[simp] theorem binomialConvolution_zero (n : Nat) :
    binomialConvolution n 0 = Nat.choose (2 * n) 0 := by
  simp [binomialConvolution, coefficientConvolution]

@[simp] theorem binomialConvolution_one (n : Nat) :
    binomialConvolution n 1 = Nat.choose (2 * n) 1 := by
  change Nat.choose n 0 * Nat.choose n (1 - 0) +
      (Nat.choose n 1 * Nat.choose n (1 - 1) + 0) = Nat.choose (2 * n) 1
  simp [Nat.two_mul]

/-- Pascal's rule in the zero-extended sequence form used by convolution. -/
theorem choose_succ_eq_choose_add_prev (n i : Nat) :
    Nat.choose (n + 1) i = Nat.choose n i + prevCoeff (Nat.choose n) i := by
  cases i with
  | zero => simp [prevCoeff]
  | succ i =>
      simpa [prevCoeff, Nat.add_comm] using Nat.choose_succ_succ n i

private theorem range_succ_append (m : Nat) :
    List.range (m + 1) = List.range m ++ [m] := by
  simpa using (List.range_succ : List.range (m + 1) = List.range m ++ [m])

private theorem range_succ_shift (m : Nat) :
    List.range (m + 1) = 0 :: (List.range m).map (fun i => i + 1) := by
  simpa using (List.range_succ_eq_map :
    List.range (m + 1) = 0 :: (List.range m).map Nat.succ)

private theorem range_tail_two (d : Nat) :
    List.range (d + 3) =
      0 :: (List.range (d + 1)).map (fun i => i + 1) ++ [d + 2] := by
  rw [show d + 3 = (d + 2) + 1 by omega, range_succ_shift,
    range_succ_append (d + 1)]
  simp [List.map_append]

private theorem range_tail_four (d : Nat) :
    List.range (d + 5) =
      0 :: 1 :: (List.range (d + 1)).map (fun i => i + 2) ++ [d + 3, d + 4] := by
  rw [show d + 5 = (d + 4) + 1 by omega, range_succ_shift,
    show d + 4 = (d + 3) + 1 by omega, range_succ_shift,
    range_succ_append (d + 2), range_succ_append (d + 1)]
  simp [List.map_append, Nat.add_assoc]

private theorem range_boundary_three {n : Nat} (hn : 3 <= n) :
    List.range n = 0 :: (List.range (n - 2)).map (fun i => i + 1) ++ [n - 1] := by
  have hshape : n = (n - 3) + 3 := by omega
  rw [hshape, range_tail_two (n - 3)]
  congr 1

private theorem range_boundary_five {n : Nat} (hn : 4 <= n) :
    List.range (n + 1) =
      0 :: 1 :: (List.range (n - 3)).map (fun i => i + 2) ++ [n - 1, n] := by
  have hshape : n + 1 = (n - 4) + 5 := by omega
  rw [hshape, range_tail_four (n - 4)]
  simp [show n - 4 + 1 = n - 3 by omega,
    show n - 4 + 3 = n - 1 by omega,
    show n - 4 + 4 = n by omega]

private theorem range_boundary_two_endpoints {n : Nat} (hn : 5 <= n) :
    List.range n =
      0 :: 1 :: (List.range (n - 4)).map (fun i => i + 2) ++ [n - 2, n - 1] := by
  have hshape : n = (n - 5) + 5 := by omega
  rw [hshape, range_tail_four (n - 5)]
  simp [show n - 5 + 1 = n - 4 by omega,
    show n - 5 + 3 = n - 2 by omega,
    show n - 5 + 4 = n - 1 by omega]

theorem c_le_binomialConvolution (n k : Nat) :
    c n k <= binomialConvolution n (k + 2) := by
  have hshift :
      c n k <=
        ((List.range (k + 1)).map
          (fun i => Nat.choose n (i + 1) * Nat.choose n (k + 1 - i))).sum := by
    unfold c
    apply sum_map_le_sum_map
    intro i hi
    have hlt : i < k + 1 := List.mem_range.mp hi
    have hright : k - i + 1 = k + 1 - i := by omega
    calc
      fCoeff n i * fCoeff n (k - i) <=
          Nat.choose n (i + 1) * Nat.choose n ((k - i) + 1) :=
        Nat.mul_le_mul (fCoeff_le_choose_succ n i) (fCoeff_le_choose_succ n (k - i))
      _ = Nat.choose n (i + 1) * Nat.choose n (k + 1 - i) := by rw [hright]
  unfold binomialConvolution coefficientConvolution
  rw [show k + 2 + 1 = k + 3 by omega, range_tail_two k]
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_map,
    List.map_nil, List.sum_nil]
  calc
    c n k <=
        ((List.range (k + 1)).map
          (fun i => Nat.choose n (i + 1) * Nat.choose n (k + 1 - i))).sum := hshift
    _ <= Nat.choose n 0 * Nat.choose n (k + 2 - 0) +
          ((List.range (k + 1)).map
            (fun x => Nat.choose n (x + 1) * Nat.choose n (k + 2 - (x + 1)))).sum +
          (Nat.choose n (k + 2) * Nat.choose n (k + 2 - (k + 2)) + 0) := by
        have hmap :
            ((List.range (k + 1)).map
              (fun i => Nat.choose n (i + 1) * Nat.choose n (k + 1 - i))).sum =
            ((List.range (k + 1)).map
              (fun x => Nat.choose n (x + 1) * Nat.choose n (k + 2 - (x + 1)))).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro i hi
          have hlt : i < k + 1 := List.mem_range.mp hi
          have hsub : k + 2 - (i + 1) = k + 1 - i := by omega
          rw [hsub]
        rw [hmap]
        omega

theorem boundary_middle_term_eq_fCoeff {n x : Nat}
    (hxlt : x < n) (hx0 : x ≠ 0) (hxn : x + 1 ≠ n) :
    Nat.choose n (x + 1) * Nat.choose n (n + 1 - (x + 1)) =
      fCoeff n x * fCoeff n (n - 1 - x) := by
  have hright_pos : n - 1 - x ≠ 0 := by
    intro hzero
    omega
  have hright : n + 1 - (x + 1) = (n - 1 - x) + 1 := by omega
  rw [fCoeff_pos hx0, fCoeff_pos hright_pos, a, a, hright]

theorem boundary_middle_sum_eq_fCoeff {n : Nat} (hn : 3 <= n) :
    ((List.range (n - 2)).map
      (fun i => Nat.choose n (i + 2) * Nat.choose n (n + 1 - (i + 2)))).sum =
    ((List.range (n - 2)).map
      (fun i => fCoeff n (i + 1) * fCoeff n (n - 1 - (i + 1)))).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have hlt : i < n - 2 := List.mem_range.mp hi
  exact boundary_middle_term_eq_fCoeff
    (n := n) (x := i + 1) (by omega) (by omega) (by omega)

theorem boundary_center_middle_term_eq_fCoeff {n x : Nat}
    (_hxlt : x < n) (hx0 : x ≠ 0) (hxn : x + 3 <= n) :
    Nat.choose n (x + 1) * Nat.choose n (n - (x + 1)) =
      fCoeff n x * fCoeff n (n - 2 - x) := by
  have hright_pos : n - 2 - x ≠ 0 := by
    intro hzero
    omega
  have hright : n - (x + 1) = (n - 2 - x) + 1 := by omega
  rw [fCoeff_pos hx0, fCoeff_pos hright_pos, a, a, hright]

theorem boundary_center_middle_sum_eq_fCoeff {n : Nat} (hn : 4 <= n) :
    ((List.range (n - 3)).map
      (fun i => Nat.choose n (i + 2) * Nat.choose n (n - (i + 2)))).sum =
    ((List.range (n - 3)).map
      (fun i => fCoeff n (i + 1) * fCoeff n (n - 2 - (i + 1)))).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have hlt : i < n - 3 := List.mem_range.mp hi
  exact boundary_center_middle_term_eq_fCoeff
    (n := n) (x := i + 1) (by omega) (by omega) (by omega)

theorem boundary_pred_middle_term_eq_fCoeff {n x : Nat}
    (_hxlt : x < n) (hx0 : x ≠ 0) (hxn : x + 4 <= n) :
    Nat.choose n (x + 1) * Nat.choose n (n - 1 - (x + 1)) =
      fCoeff n x * fCoeff n (n - 3 - x) := by
  have hright_pos : n - 3 - x ≠ 0 := by
    intro hzero
    omega
  have hright : n - 1 - (x + 1) = (n - 3 - x) + 1 := by omega
  rw [fCoeff_pos hx0, fCoeff_pos hright_pos, a, a, hright]

theorem boundary_pred_middle_sum_eq_fCoeff {n : Nat} (hn : 5 <= n) :
    ((List.range (n - 4)).map
      (fun i => Nat.choose n (i + 2) * Nat.choose n (n - 1 - (i + 2)))).sum =
    ((List.range (n - 4)).map
      (fun i => fCoeff n (i + 1) * fCoeff n (n - 3 - (i + 1)))).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have hlt : i < n - 4 := List.mem_range.mp hi
  exact boundary_pred_middle_term_eq_fCoeff
    (n := n) (x := i + 1) (by omega) (by omega) (by omega)

theorem c_boundary_pred_eq_choose_succ_of_three_le {n : Nat} (hn : 3 <= n) :
    c n (n - 1) + 2 * n = Nat.choose (2 * n) (n + 1) := by
  have hvand := binomialConvolution_eq_choose n (n + 1)
  rw [← hvand]
  unfold binomialConvolution coefficientConvolution c
  rw [show n + 1 + 1 = (n - 1) + 3 by omega,
    range_tail_two (n - 1), show n - 1 + 1 = n by omega,
    range_boundary_three hn]
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    List.map_map, List.map_nil, List.sum_nil, Nat.choose_zero_right,
    Nat.zero_add]
  have hmid := boundary_middle_sum_eq_fCoeff hn
  have hmid' :
      ((List.range (n - 2)).map
        ((fun i => Nat.choose n i * Nat.choose n (n + 1 - i)) ∘
          (fun i => i + 1) ∘ fun i => i + 1)).sum =
      ((List.range (n - 2)).map
        ((fun i => fCoeff n i * fCoeff n (n - 1 - i)) ∘ fun i => i + 1)).sum := by
    simpa [Function.comp_def, Nat.add_assoc] using hmid
  rw [hmid']
  have hchoose_after : Nat.choose n (n - 1 + 2) = 0 := by
    exact Nat.choose_eq_zero_of_lt (by omega)
  have hchoose_self : Nat.choose n (n - 1 + 1) = 1 := by
    rw [Nat.sub_add_cancel (show 1 <= n by omega)]
    exact Nat.choose_self n
  have hchoose_pred : Nat.choose n (n - 1) = n := by
    calc
      Nat.choose n (n - 1) = Nat.choose n 1 := by
        exact Nat.choose_symm (n := n) (k := 1) (by omega)
      _ = n := Nat.choose_one_right n
  simp [fCoeff_zero, hchoose_after, hchoose_self, hchoose_pred]
  omega

theorem c_boundary_center_eq_choose_of_four_le {n : Nat} (hn : 4 <= n) :
    c n (n - 2) + 2 * n * n + 2 = Nat.choose (2 * n) n := by
  have hvand := binomialConvolution_eq_choose n n
  rw [← hvand]
  unfold binomialConvolution coefficientConvolution c
  rw [range_boundary_five hn, show n - 2 + 1 = n - 1 by omega,
    range_boundary_three (n := n - 1) (by omega),
    show n - 1 - 2 = n - 3 by omega]
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    List.map_map, List.map_nil, List.sum_nil, Nat.choose_zero_right,
    Nat.sub_zero]
  have hmid := boundary_center_middle_sum_eq_fCoeff hn
  have hmid' :
      ((List.range (n - 3)).map
        ((fun i => Nat.choose n i * Nat.choose n (n - i)) ∘ fun i => i + 2)).sum =
      ((List.range (n - 3)).map
        ((fun i => fCoeff n i * fCoeff n (n - 2 - i)) ∘ fun i => i + 1)).sum := by
    simpa [Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmid
  rw [hmid']
  have hchoose_self : Nat.choose n n = 1 := Nat.choose_self n
  have hchoose_pred : Nat.choose n (n - 1) = n := by
    calc
      Nat.choose n (n - 1) = Nat.choose n 1 := by
        exact Nat.choose_symm (n := n) (k := 1) (by omega)
      _ = n := Nat.choose_one_right n
  have hchoose_sub_pred : Nat.choose n (n - (n - 1)) = n := by
    rw [show n - (n - 1) = 1 by omega]
    exact Nat.choose_one_right n
  have hchoose_sub_self : Nat.choose n (n - n) = 1 := by
    rw [Nat.sub_self]
    exact Nat.choose_zero_right n
  have hf_right_endpoint :
      fCoeff n (n - 2 - (n - 1 - 1)) = 0 := by
    rw [show n - 2 - (n - 1 - 1) = 0 by omega]
    exact fCoeff_zero n
  rw [hchoose_sub_pred]
  simp [fCoeff_zero, hchoose_pred, hf_right_endpoint]
  nlinarith

theorem c_boundary_pred_pred_eq_choose_pred_of_five_le {n : Nat} (hn : 5 <= n) :
    c n (n - 3) + 2 * n * a n 1 + 2 * n = Nat.choose (2 * n) (n - 1) := by
  have hvand := binomialConvolution_eq_choose n (n - 1)
  rw [← hvand]
  unfold binomialConvolution coefficientConvolution c
  rw [show n - 1 + 1 = n by omega, show n - 3 + 1 = n - 2 by omega,
    range_boundary_two_endpoints hn,
    show n - 2 = (n - 5) + 3 by omega, range_tail_two (n - 5),
    show n - 5 + 1 = n - 4 by omega,
    show n - 5 + 2 = n - 3 by omega]
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    List.map_map, List.map_nil, List.sum_nil, Nat.choose_zero_right,
    Nat.sub_zero]
  have hmid := boundary_pred_middle_sum_eq_fCoeff hn
  have hmid' :
      ((List.range (n - 4)).map
        ((fun i => Nat.choose n i * Nat.choose n (n - 1 - i)) ∘ fun i => i + 2)).sum =
      ((List.range (n - 4)).map
        ((fun i => fCoeff n i * fCoeff n (n - 3 - i)) ∘ fun i => i + 1)).sum := by
    simpa [Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmid
  rw [hmid']
  have hchoose_pred : Nat.choose n (n - 1) = n := by
    calc
      Nat.choose n (n - 1) = Nat.choose n 1 := by
        exact Nat.choose_symm (n := n) (k := 1) (by omega)
      _ = n := Nat.choose_one_right n
  have hchoose_one : Nat.choose n 1 = n := Nat.choose_one_right n
  have hchoose_two_left : Nat.choose n (n - 2) = a n 1 := by
    calc
      Nat.choose n (n - 2) = Nat.choose n 2 := by
        exact Nat.choose_symm (n := n) (k := 2) (by omega)
      _ = a n 1 := by rfl
  have hchoose_sub_pred : Nat.choose n (n - 1 - (n - 2)) = n := by
    rw [show n - 1 - (n - 2) = 1 by omega]
    exact Nat.choose_one_right n
  have hchoose_sub_last : Nat.choose n (n - 1 - (n - 1)) = 1 := by
    rw [show n - 1 - (n - 1) = 0 by omega]
    exact Nat.choose_zero_right n
  have hf_right_endpoint :
      fCoeff n (n - 3 - (n - 5 + 2)) = 0 := by
    rw [show n - 3 - (n - 5 + 2) = 0 by omega]
    exact fCoeff_zero n
  rw [show n - 5 + 3 = n - 2 by omega,
    show n - 1 - 1 = n - 2 by omega,
    show n - 3 - (n - 3) = 0 by omega]
  rw [hchoose_sub_pred, hchoose_sub_last]
  simp [fCoeff_zero, hchoose_pred, hchoose_one, hchoose_two_left]
  nlinarith

/--
At a right-tail index, the coefficient convolution is the full binomial
convolution with the four forced-zero endpoint terms restored.
-/
theorem c_tail_eq_choose_convolution (n d : Nat) (hnd : n <= d + 2) :
    c n (d + 2) =
      ((List.range (d + 5)).map
        (fun i => Nat.choose n i * Nat.choose n (d + 4 - i))).sum := by
  have hthree : Nat.choose n (d + 3) = 0 :=
    Nat.choose_eq_zero_of_lt (by omega)
  have hfour : Nat.choose n (d + 4) = 0 :=
    Nat.choose_eq_zero_of_lt (by omega)
  unfold c
  rw [show d + 2 + 1 = d + 3 by omega, range_tail_two, range_tail_four]
  simp [fCoeff, a, List.map_append, hthree, hfour]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have hlt : i < d + 1 := List.mem_range.mp hi
  have hle : i <= d := by omega
  have hright : d + 1 - i ≠ 0 :=
    Nat.ne_of_gt (Nat.sub_pos_of_lt (by omega))
  have hright_arg : d + 2 - i = d + 1 - i + 1 := by omega
  simp [hright, hright_arg]

/-- The paper-indexed form of the right-tail convolution reindexing. -/
theorem c_tail_eq_choose_convolution_of_le {n k : Nat}
    (hn : 2 <= n) (hnk : n <= k) :
    c n k =
      ((List.range (k + 3)).map
        (fun i => Nat.choose n i * Nat.choose n (k + 2 - i))).sum := by
  cases k with
  | zero => omega
  | succ k =>
      cases k with
      | zero => omega
      | succ d =>
          simpa [Nat.add_assoc] using
            c_tail_eq_choose_convolution n d (by omega)

theorem c_tail_eq_binomialConvolution_of_le {n k : Nat}
    (hn : 2 <= n) (hnk : n <= k) :
    c n k = binomialConvolution n (k + 2) := by
  simpa [binomialConvolution, coefficientConvolution, Nat.add_assoc] using
    c_tail_eq_choose_convolution_of_le hn hnk

/-- Manuscript tail formula: after the support boundary, `U` is a Pascal row. -/
theorem U_tail_eq_choose {n k : Nat} (hn : 2 <= n) (hnk : n <= k) :
    U n k = Nat.choose (2 * n) (k + 2) := by
  unfold U
  rw [c_tail_eq_binomialConvolution_of_le hn hnk, binomialConvolution_eq_choose]
  have hf : fCoeff n k = 0 :=
    fCoeff_eq_zero_of_lt (by omega)
  simp [hf]

/-- The corresponding right-tail formula for the shifted core sequence `V`. -/
theorem V_tail_eq_choose_succ {n d : Nat}
    (hn : 2 <= n) (hnd : n <= d) :
    V n (d + 1) = Nat.choose (2 * n) (d + 2) := by
  rw [V_succ_eq_U_add_endpoint, U_tail_eq_choose hn (by omega)]
  have hf : fCoeff n d = 0 :=
    fCoeff_eq_zero_of_lt (by omega)
  simp [hf]

/-- The `U` side of the manuscript reference-ratio bound in the Pascal tail. -/
theorem U_tail_reference_bound {n k : Nat}
    (hn : 2 <= n) (hnk : n <= k) :
    referenceDenominator k * U n (k + 1) <=
      referenceNumerator n k * U n k := by
  unfold referenceDenominator referenceNumerator
  rw [U_tail_eq_choose hn (by omega), U_tail_eq_choose hn hnk]
  have hrec := Nat.choose_succ_right_eq (2 * n) (k + 2)
  calc
    (k + 2) * Nat.choose (2 * n) (k + 3) <=
        (k + 3) * Nat.choose (2 * n) (k + 3) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = (2 * n - (k + 2)) * Nat.choose (2 * n) (k + 2) := by
      rw [Nat.mul_comm]
      simpa [Nat.mul_comm] using hrec
    _ <= (2 * n - k - 1) * Nat.choose (2 * n) (k + 2) :=
      Nat.mul_le_mul_right _ (by omega)

/-- The `V` side of the reference-ratio bound in its stable Pascal tail. -/
theorem V_tail_reference_bound {n e : Nat}
    (hn : 2 <= n) (hne : n <= e) :
    referenceNumerator n (e + 2) * prevCoeff (V n) (e + 2) <=
      referenceDenominator (e + 2) * V n (e + 2) := by
  unfold referenceNumerator referenceDenominator
  simp only [prevCoeff_succ]
  rw [V_tail_eq_choose_succ hn hne,
    V_tail_eq_choose_succ hn (by omega)]
  have hrec := Nat.choose_succ_right_eq (2 * n) (e + 2)
  calc
    (2 * n - (e + 2) - 1) * Nat.choose (2 * n) (e + 2) <=
        (2 * n - (e + 2)) * Nat.choose (2 * n) (e + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = (e + 3) * Nat.choose (2 * n) (e + 3) := by
      rw [Nat.mul_comm]
      simpa [Nat.mul_comm] using hrec.symm
    _ <= (e + 4) * Nat.choose (2 * n) (e + 3) :=
      Nat.mul_le_mul_right _ (by omega)

/--
The second synchronized cross inequality throughout the stable Pascal tail.
The three indices immediately following the support transition remain separate
boundary cases, exactly as in the manuscript proof.
-/
theorem secondSyncCross_stable_tail {n e : Nat}
    (hn : 2 <= n) (hne : n <= e) (he : e + 2 <= 2 * n - 2) :
    SecondSyncCross (U n) (V n) (e + 2) := by
  apply secondSyncCross_of_binomial_reference_bounds
  · exact referenceNumerator_positive_of_le (by omega) he
  · exact U_tail_reference_bound hn (by omega)
  · exact V_tail_reference_bound hn hne

/--
The entire right-hand branch of the second synchronized cross inequality.
Inside the support this is the Pascal-tail ratio argument; after the support
boundary it is the established zero-extension case.
-/
theorem secondSyncCross_of_n_add_two_le {n k : Nat}
    (hn : 2 <= n) (hnk : n + 2 <= k) :
    SecondSyncCross (U n) (V n) k := by
  by_cases htail : 2 * n - 1 <= k
  · exact secondSyncCross_tail htail
  · have hupper : k <= 2 * n - 2 := by omega
    have hshape : (k - 2) + 2 = k := by omega
    simpa [hshape] using
      (secondSyncCross_stable_tail (n := n) (e := k - 2) hn (by omega) (by omega))

/-- The `U` core is log-concave throughout its stable Pascal tail. -/
theorem U_tail_logConcave {n k : Nat}
    (hn : 2 <= n) (hnk : n + 1 <= k) :
    U n k * U n k >= prevCoeff (U n) k * U n (k + 1) := by
  have hprev : prevCoeff (U n) k = U n (k - 1) := by
    rw [show k = (k - 1) + 1 by omega]
    rfl
  have hUprev := U_tail_eq_choose hn (show n <= k - 1 by omega)
  have hUcurr := U_tail_eq_choose hn (show n <= k by omega)
  have hUnext := U_tail_eq_choose hn (show n <= k + 1 by omega)
  rw [hprev, hUprev, hUcurr, hUnext]
  have hkminus : k - 1 + 2 = k + 1 := by omega
  simpa [hkminus] using
    (Nat.choose_adjacent_minor (2 * n) (k + 1) (k + 2) (by omega))

/-- The shifted `V` core is log-concave throughout its stable Pascal tail. -/
theorem V_tail_logConcave {n k : Nat}
    (hn : 2 <= n) (hnk : n + 2 <= k) :
    V n k * V n k >= prevCoeff (V n) k * V n (k + 1) := by
  have hprev : prevCoeff (V n) k = V n (k - 1) := by
    rw [show k = (k - 1) + 1 by omega]
    rfl
  have hprev_index : k - 2 + 1 = k - 1 := by omega
  have hcurr_index : k - 1 + 1 = k := by omega
  have hVprev : V n (k - 1) = Nat.choose (2 * n) ((k - 2) + 2) := by
    simpa [hprev_index] using
      (V_tail_eq_choose_succ hn (show n <= k - 2 by omega))
  have hVcurr : V n k = Nat.choose (2 * n) ((k - 1) + 2) := by
    simpa [hcurr_index] using
      (V_tail_eq_choose_succ hn (show n <= k - 1 by omega))
  have hVnext : V n (k + 1) = Nat.choose (2 * n) (k + 2) := by
    exact V_tail_eq_choose_succ hn (show n <= k by omega)
  rw [hprev, hVprev, hVcurr, hVnext]
  have hkminus : k - 1 + 2 = k + 1 := by omega
  have hktwo : k - 2 + 2 = k := by omega
  simpa [hkminus, hktwo] using
    (Nat.choose_adjacent_minor (2 * n) k (k + 1) (by omega))

end ThetaNNNOne
