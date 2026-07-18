import ThetaNNNOne.TailConvolution
import ThetaNNNOne.BoundaryEstimates
import Mathlib.Tactic.FieldSimp

namespace ThetaNNNOne

/-- Boundary value used at the transition index `k = n+1` on the `V` side. -/
theorem V_boundary_succ_eq_choose {n : Nat} (hn : 2 <= n) :
    V n (n + 1) = Nat.choose (2 * n) (n + 2) := by
  simpa using V_tail_eq_choose_succ (n := n) (d := n) hn (by omega)

/-- Adjacent-ratio recurrence from `binom(2n,n)` to `binom(2n,n+1)`. -/
theorem choose_two_mul_center_succ_rat (n : Nat) :
    ((n : Rat) + 1) * (Nat.choose (2 * n) (n + 1) : Rat) =
      (n : Rat) * (Nat.choose (2 * n) n : Rat) := by
  have hrecNat := Nat.choose_succ_right_eq (2 * n) n
  have hrec :
      (Nat.choose (2 * n) (n + 1) : Rat) * ((n + 1 : Nat) : Rat) =
        (Nat.choose (2 * n) n : Rat) * ((2 * n - n : Nat) : Rat) := by
    exact_mod_cast hrecNat
  have hsub : ((2 * n - n : Nat) : Rat) = (n : Rat) := by
    exact_mod_cast (show 2 * n - n = n by omega)
  rw [hsub] at hrec
  have hnp1 : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by norm_num
  rw [hnp1] at hrec
  calc
    ((n : Rat) + 1) * (Nat.choose (2 * n) (n + 1) : Rat) =
        (Nat.choose (2 * n) (n + 1) : Rat) * ((n : Rat) + 1) := by ring
    _ = (Nat.choose (2 * n) n : Rat) * (n : Rat) := hrec
    _ = (n : Rat) * (Nat.choose (2 * n) n : Rat) := by ring

/-- Adjacent-ratio recurrence from `binom(2n,n+1)` to `binom(2n,n+2)`. -/
theorem choose_two_mul_center_succ_succ_rat {n : Nat} (hn : 1 <= n) :
    ((n : Rat) + 2) * (Nat.choose (2 * n) (n + 2) : Rat) =
      ((n : Rat) - 1) * (Nat.choose (2 * n) (n + 1) : Rat) := by
  have hrecNat := Nat.choose_succ_right_eq (2 * n) (n + 1)
  have hrec :
      (Nat.choose (2 * n) (n + 2) : Rat) * ((n + 2 : Nat) : Rat) =
        (Nat.choose (2 * n) (n + 1) : Rat) * ((2 * n - (n + 1) : Nat) : Rat) := by
    exact_mod_cast hrecNat
  have hsub : ((2 * n - (n + 1) : Nat) : Rat) = (n : Rat) - 1 := by
    have hsubInt : ((2 * n - (n + 1) : Nat) : Int) = (n : Int) - 1 := by omega
    exact_mod_cast hsubInt
  rw [hsub] at hrec
  have hnp2 : ((n + 2 : Nat) : Rat) = (n : Rat) + 2 := by norm_num
  rw [hnp2] at hrec
  calc
    ((n : Rat) + 2) * (Nat.choose (2 * n) (n + 2) : Rat) =
        (Nat.choose (2 * n) (n + 2) : Rat) * ((n : Rat) + 2) := by ring
    _ = (Nat.choose (2 * n) (n + 1) : Rat) * ((n : Rat) - 1) := hrec
    _ = ((n : Rat) - 1) * (Nat.choose (2 * n) (n + 1) : Rat) := by ring

/--
Algebraic bridge from the first-boundary truncated-convolution restoration
to the exact boundary value for `V_n`.
-/
theorem V_boundary_eq_of_c_boundary {n : Nat} (hn : 2 <= n)
    (hc : c n (n - 1) + 2 * n = Nat.choose (2 * n) (n + 1)) :
    (V n n : Rat) =
      ((n : Rat) / ((n : Rat) + 1)) * (Nat.choose (2 * n) n : Rat) + (n : Rat) := by
  have hVrewrite : V n n = V n ((n - 1) + 1) := by
    congr
    omega
  rw [hVrewrite]
  rw [V_succ_eq_U_add_endpoint]
  have hf : fCoeff n (n - 1) = 1 := fCoeff_at_row_end hn
  have hU : U n (n - 1) = c n (n - 1) + 3 := by
    unfold U
    simp [hf]
  rw [hU, hf]
  have hcRat :
      (c n (n - 1) : Rat) + 2 * (n : Rat) =
        (Nat.choose (2 * n) (n + 1) : Rat) := by
    exact_mod_cast hc
  have hchoose := choose_two_mul_center_succ_rat n
  have hpos : (n : Rat) + 1 ≠ 0 := by positivity
  have hchoose_div :
      (Nat.choose (2 * n) (n + 1) : Rat) =
        ((n : Rat) / ((n : Rat) + 1)) * (Nat.choose (2 * n) n : Rat) := by
    field_simp [hpos]
    linarith
  rw [← hchoose_div]
  have hleft :
      ((c n (n - 1) + 3 + 3 * (n - 1) * 1 : Nat) : Rat) =
        (c n (n - 1) : Rat) + 3 * (n : Rat) := by
    have hnat : c n (n - 1) + 3 + 3 * (n - 1) * 1 = c n (n - 1) + 3 * n := by
      omega
    rw [hnat]
    push_cast
    ring
  rw [hleft]
  linarith

/-- Exact boundary value for `V_n` after restoring the first boundary convolution. -/
theorem V_boundary_eq {n : Nat} (hn : 3 <= n) :
    (V n n : Rat) =
      ((n : Rat) / ((n : Rat) + 1)) * (Nat.choose (2 * n) n : Rat) + (n : Rat) := by
  exact V_boundary_eq_of_c_boundary (n := n) (by omega)
    (c_boundary_pred_eq_choose_succ_of_three_le hn)

/-- Exact boundary value for `U_{n-1}` in terms of `binom(2n,n+1)`. -/
theorem U_boundary_pred_eq {n : Nat} (hn : 3 <= n) :
    (U n (n - 1) : Rat) = (Nat.choose (2 * n) (n + 1) : Rat) - 2 * (n : Rat) + 3 := by
  have hc := c_boundary_pred_eq_choose_succ_of_three_le hn
  have hf : fCoeff n (n - 1) = 1 := fCoeff_at_row_end (by omega)
  unfold U
  rw [hf]
  have hcRat :
      (c n (n - 1) : Rat) + 2 * (n : Rat) =
        (Nat.choose (2 * n) (n + 1) : Rat) := by
    exact_mod_cast hc
  push_cast
  linarith

/-- Rat form of the `U` reference bound at the transition boundary `k = n-1`. -/
theorem U_boundary_pred_reference_bound_rat {n : Nat} (hn : 3 <= n) :
    (referenceDenominator (n - 1) : Rat) * (U n n : Rat) <=
      (referenceNumerator n (n - 1) : Rat) * (U n (n - 1) : Rat) := by
  unfold referenceNumerator referenceDenominator
  rw [show 2 * n - (n - 1) - 1 = n by omega,
    show n - 1 + 2 = n + 1 by omega]
  have hUpred := U_boundary_pred_eq (n := n) hn
  have hUnNat := U_tail_eq_choose (n := n) (k := n) (by omega) (by omega)
  have hUn : (U n n : Rat) = (Nat.choose (2 * n) (n + 2) : Rat) := by
    exact_mod_cast hUnNat
  have hcenter := choose_two_mul_center_succ_rat n
  have hsucc := choose_two_mul_center_succ_succ_rat (n := n) (by omega)
  have hsuccClosed :
      (Nat.choose (2 * n) (n + 2) : Rat) =
        ((n : Rat) * ((n : Rat) - 1) / (((n : Rat) + 1) * ((n : Rat) + 2))) *
          (Nat.choose (2 * n) n : Rat) := by
    have hpos1 : (n : Rat) + 1 ≠ 0 := by positivity
    have hpos2 : (n : Rat) + 2 ≠ 0 := by positivity
    field_simp [hpos1, hpos2]
    nlinarith
  have hcenterClosed :
      (Nat.choose (2 * n) (n + 1) : Rat) =
        ((n : Rat) / ((n : Rat) + 1)) * (Nat.choose (2 * n) n : Rat) := by
    have hpos : (n : Rat) + 1 ≠ 0 := by positivity
    field_simp [hpos]
    nlinarith
  have hcentralNat : Nat.choose (2 * n) 2 <= Nat.choose (2 * n) n :=
    choose_two_mul_le_central n 2
  have hcentral :
      (n : Rat) * (2 * (n : Rat) - 1) <= (Nat.choose (2 * n) n : Rat) := by
    have hcentral' :
        ((n * (2 * n - 1) : Nat) : Rat) <= (Nat.choose (2 * n) n : Rat) := by
      simpa [choose_two_mul_two_closed] using
        (show (Nat.choose (2 * n) 2 : Rat) <= (Nat.choose (2 * n) n : Rat) by
          exact_mod_cast hcentralNat)
    have hcast : ((n * (2 * n - 1) : Nat) : Rat) =
        (n : Rat) * (2 * (n : Rat) - 1) := by
      have hsub : ((2 * n - 1 : Nat) : Rat) = 2 * (n : Rat) - 1 := by
        have hInt : ((2 * n - 1 : Nat) : Int) = 2 * (n : Int) - 1 := by omega
        exact_mod_cast hInt
      rw [Nat.cast_mul, hsub]
    simpa [hcast] using hcentral'
  rw [hUpred, hUn, hsuccClosed, hcenterClosed]
  field_simp
  norm_num at *
  nlinarith

/-- Nat form of the `U` reference bound at the transition boundary `k = n-1`. -/
theorem U_boundary_pred_reference_bound {n : Nat} (hn : 3 <= n) :
    referenceDenominator (n - 1) * U n n <=
      referenceNumerator n (n - 1) * U n (n - 1) := by
  have h := U_boundary_pred_reference_bound_rat (n := n) hn
  exact_mod_cast h

/-- Exact boundary value for `U_{n-2}` from the center-boundary convolution restoration. -/
theorem U_boundary_pred_pred_eq {n : Nat} (hn : 4 <= n) :
    (U n (n - 2) : Rat) =
      (Nat.choose (2 * n) n : Rat) - 2 * (n : Rat) ^ 2 + 3 * (n : Rat) - 2 := by
  have hchoose_pred : Nat.choose n (n - 1) = n := by
    calc
      Nat.choose n (n - 1) = Nat.choose n 1 := by
        exact Nat.choose_symm (n := n) (k := 1) (by omega)
      _ = n := Nat.choose_one_right n
  have hf : fCoeff n (n - 2) = n := by
    rw [fCoeff_pos (by omega)]
    simpa [a, show n - 2 + 1 = n - 1 by omega] using hchoose_pred
  have hc := c_boundary_center_eq_choose_of_four_le hn
  -- The Nat identity uses `2 * n * n`; rewrite to `2 * n ^ 2` over Rat.
  have hcRat :
      (c n (n - 2) : Rat) + 2 * (n : Rat) * (n : Rat) + 2 =
        (Nat.choose (2 * n) n : Rat) := by
    exact_mod_cast hc
  unfold U
  rw [hf]
  push_cast
  linarith

/--
Lower reference-ratio estimate for `U` at the first transition boundary
`k = n-1`: `n * U_{n-2} <= (n+1) * U_{n-1}`.

After substituting the boundary closed forms, the central binomial terms cancel by
`(n+1) binom(2n,n+1) = n binom(2n,n)`, and the remainder is the cubic
`2 n^3 - 5 n^2 + 3 n + 3 >= 0`.
-/
theorem U_boundary_first_lower_reference_bound_rat {n : Nat} (hn : 4 <= n) :
    (referenceNumerator n (n - 1) : Rat) * (U n (n - 2) : Rat) <=
      (referenceDenominator (n - 1) : Rat) * (U n (n - 1) : Rat) := by
  unfold referenceNumerator referenceDenominator
  rw [show 2 * n - (n - 1) - 1 = n by omega,
    show n - 1 + 2 = n + 1 by omega]
  have hUpred := U_boundary_pred_eq (n := n) (by omega)
  have hUpredpred := U_boundary_pred_pred_eq (n := n) hn
  have hcenter := choose_two_mul_center_succ_rat n
  have hn1cast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by norm_num
  -- After cancellation: (n+1)*U_{n-1} - n*U_{n-2} = 2n^3 - 5n^2 + 3n + 3.
  have hdiff :
      ((n : Rat) + 1) * (U n (n - 1) : Rat) - (n : Rat) * (U n (n - 2) : Rat) =
        2 * (n : Rat) ^ 3 - 5 * (n : Rat) ^ 2 + 3 * (n : Rat) + 3 := by
    rw [hUpred, hUpredpred]
    have hcancel :
        ((n : Rat) + 1) * (Nat.choose (2 * n) (n + 1) : Rat) -
          (n : Rat) * (Nat.choose (2 * n) n : Rat) = 0 := by
      linarith [hcenter]
    calc
      ((n : Rat) + 1) *
            ((Nat.choose (2 * n) (n + 1) : Rat) - 2 * (n : Rat) + 3) -
          (n : Rat) *
            ((Nat.choose (2 * n) n : Rat) - 2 * (n : Rat) ^ 2 + 3 * (n : Rat) - 2) =
        (((n : Rat) + 1) * (Nat.choose (2 * n) (n + 1) : Rat) -
            (n : Rat) * (Nat.choose (2 * n) n : Rat)) +
          ((n : Rat) + 1) * (-(2 * (n : Rat)) + 3) -
          (n : Rat) * (-(2 * (n : Rat) ^ 2) + 3 * (n : Rat) - 2) := by
        ring
      _ = 0 + ((n : Rat) + 1) * (-(2 * (n : Rat)) + 3) -
          (n : Rat) * (-(2 * (n : Rat) ^ 2) + 3 * (n : Rat) - 2) := by
        rw [hcancel]
      _ = 2 * (n : Rat) ^ 3 - 5 * (n : Rat) ^ 2 + 3 * (n : Rat) + 3 := by
        ring
  have hpoly :
      0 ≤ 2 * (n : Rat) ^ 3 - 5 * (n : Rat) ^ 2 + 3 * (n : Rat) + 3 := by
    have hn4 : (4 : Rat) ≤ (n : Rat) := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n : Rat) - 4), pow_two_nonneg (n : Rat)]
  rw [hn1cast]
  linarith

/-- Nat form of the `U` lower reference bound at `k = n-1`. -/
theorem U_boundary_first_lower_reference_bound {n : Nat} (hn : 4 <= n) :
    referenceNumerator n (n - 1) * prevCoeff (U n) (n - 1) <=
      referenceDenominator (n - 1) * U n (n - 1) := by
  have hprev : prevCoeff (U n) (n - 1) = U n (n - 2) := by
    have h : n - 1 = (n - 2) + 1 := by omega
    rw [h]; rfl
  rw [hprev]
  have h := U_boundary_first_lower_reference_bound_rat (n := n) hn
  exact_mod_cast h

/--
Lower reference-ratio estimate for `U` at the center boundary `k = n`:
`(n-1) * U_{n-1} <= (n+2) * U_n`.

The Pascal recurrence cancels the binomial main terms, leaving
`(n-1)(2n-3) >= 0`.
-/
theorem U_boundary_center_lower_reference_bound_rat {n : Nat} (hn : 3 <= n) :
    (referenceNumerator n n : Rat) * (U n (n - 1) : Rat) <=
      (referenceDenominator n : Rat) * (U n n : Rat) := by
  unfold referenceNumerator referenceDenominator
  rw [show 2 * n - n - 1 = n - 1 by omega]
  have hUpred := U_boundary_pred_eq (n := n) hn
  have hUnNat := U_tail_eq_choose (n := n) (k := n) (by omega) (by omega)
  have hUn : (U n n : Rat) = (Nat.choose (2 * n) (n + 2) : Rat) := by
    exact_mod_cast hUnNat
  have hrec := choose_two_mul_center_succ_succ_rat (n := n) (by omega)
  have hn1cast : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
    have hInt : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
    exact_mod_cast hInt
  have hn2cast : ((n + 2 : Nat) : Rat) = (n : Rat) + 2 := by norm_num
  rw [hn1cast, hn2cast, hUpred, hUn]
  have hdiff :
      ((n : Rat) + 2) * (Nat.choose (2 * n) (n + 2) : Rat) -
        ((n : Rat) - 1) *
          ((Nat.choose (2 * n) (n + 1) : Rat) - 2 * (n : Rat) + 3) =
        ((n : Rat) - 1) * (2 * (n : Rat) - 3) := by
    linarith [hrec]
  have hnonneg : 0 ≤ ((n : Rat) - 1) * (2 * (n : Rat) - 3) := by
    have hn3 : (3 : Rat) ≤ (n : Rat) := by exact_mod_cast hn
    nlinarith
  linarith

/-- Nat form of the `U` lower reference bound at `k = n`. -/
theorem U_boundary_center_lower_reference_bound {n : Nat} (hn : 3 <= n) :
    referenceNumerator n n * prevCoeff (U n) n <=
      referenceDenominator n * U n n := by
  have hprev : prevCoeff (U n) n = U n (n - 1) := by
    have h : n = (n - 1) + 1 := by omega
    rw [h]; rfl
  rw [hprev]
  have h := U_boundary_center_lower_reference_bound_rat (n := n) hn
  exact_mod_cast h

/-- Exact boundary value for `V_{n-1}` in terms of the central coefficient. -/
theorem V_boundary_pred_eq {n : Nat} (hn : 4 <= n) :
    (V n (n - 1) : Rat) =
      (Nat.choose (2 * n) n : Rat) + (n : Rat) ^ 2 - 2 := by
  have hVrewrite : V n (n - 1) = V n ((n - 2) + 1) := by
    congr
    omega
  rw [hVrewrite]
  rw [V_succ_eq_U_add_endpoint]
  have hchoose_pred : Nat.choose n (n - 1) = n := by
    calc
      Nat.choose n (n - 1) = Nat.choose n 1 := by
        exact Nat.choose_symm (n := n) (k := 1) (by omega)
      _ = n := Nat.choose_one_right n
  have hf : fCoeff n (n - 2) = n := by
    rw [fCoeff_pos (by omega)]
    simpa [a, show n - 2 + 1 = n - 1 by omega] using hchoose_pred
  have hc := c_boundary_center_eq_choose_of_four_le hn
  have hcRat :
      (c n (n - 2) : Rat) + 2 * (n : Rat) * (n : Rat) + 2 =
        (Nat.choose (2 * n) n : Rat) := by
    exact_mod_cast hc
  unfold U
  rw [hf]
  have hnminus : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
    have hInt : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
    exact_mod_cast hInt
  have hleft :
      ((c n (n - 2) + 3 * n + 3 * (n - 1) * n : Nat) : Rat) =
        (c n (n - 2) : Rat) + 3 * (n : Rat) ^ 2 := by
    push_cast
    rw [hnminus]
    ring
  rw [hleft]
  nlinarith

/-- Exact boundary value for `V_{n-2}` in terms of the central coefficient. -/
theorem V_boundary_pred_pred_eq {n : Nat} (hn : 5 <= n) :
    (V n (n - 2) : Rat) =
      ((n : Rat) / ((n : Rat) + 1)) * (Nat.choose (2 * n) n : Rat) +
        ((n : Rat) ^ 2 * ((n : Rat) - 1)) / 2 - 2 * (n : Rat) := by
  have hVrewrite : V n (n - 2) = V n ((n - 3) + 1) := by
    congr
    omega
  rw [hVrewrite]
  rw [V_succ_eq_U_add_endpoint]
  have hchoose_two_left : Nat.choose n (n - 2) = a n 1 := by
    calc
      Nat.choose n (n - 2) = Nat.choose n 2 := by
        exact Nat.choose_symm (n := n) (k := 2) (by omega)
      _ = a n 1 := by rfl
  have hf : fCoeff n (n - 3) = a n 1 := by
    rw [fCoeff_pos (by omega)]
    simpa [a, show n - 3 + 1 = n - 2 by omega] using hchoose_two_left
  have hc := c_boundary_pred_pred_eq_choose_pred_of_five_le hn
  have hcRat :
      (c n (n - 3) : Rat) + 2 * (n : Rat) * (a n 1 : Rat) + 2 * (n : Rat) =
        (Nat.choose (2 * n) (n - 1) : Rat) := by
    exact_mod_cast hc
  have ha1Nat := two_mul_a_one n
  have ha1 :
      (2 : Rat) * (a n 1 : Rat) = (n : Rat) * ((n : Rat) - 1) := by
    have hcast :
        (2 : Rat) * (a n 1 : Rat) = (a n 0 : Rat) * ((n - 1 : Nat) : Rat) := by
      exact_mod_cast ha1Nat
    rw [a_zero_right] at hcast
    have hnminus : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
      have hInt : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
      exact_mod_cast hInt
    rw [hnminus] at hcast
    exact hcast
  have hsymm : Nat.choose (2 * n) (n - 1) = Nat.choose (2 * n) (n + 1) := by
    have hsub : 2 * n - (n + 1) = n - 1 := by omega
    rw [← hsub]
    exact Nat.choose_symm (n := 2 * n) (k := n + 1) (by omega)
  have hcenter := choose_two_mul_center_succ_rat n
  have hchoosePred :
      (Nat.choose (2 * n) (n - 1) : Rat) =
        ((n : Rat) / ((n : Rat) + 1)) * (Nat.choose (2 * n) n : Rat) := by
    rw [hsymm]
    have hpos : (n : Rat) + 1 ≠ 0 := by positivity
    field_simp [hpos]
    nlinarith
  unfold U
  rw [hf]
  have hnminus : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
    have hInt : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
    exact_mod_cast hInt
  have hleft :
      ((c n (n - 3) + 3 * a n 1 + 3 * (n - 1) * a n 1 : Nat) : Rat) =
        (c n (n - 3) : Rat) + 3 * (n : Rat) * (a n 1 : Rat) := by
    push_cast
    rw [hnminus]
    ring
  rw [hleft]
  nlinarith

/-- Rat form of the `V` reference bound at the third transition boundary `k = n+1`. -/
theorem V_boundary_third_reference_bound_rat {n : Nat} (hn : 3 <= n) :
    (referenceNumerator n (n + 1) : Rat) * (prevCoeff (V n) (n + 1) : Rat) <=
      (referenceDenominator (n + 1) : Rat) * (V n (n + 1) : Rat) := by
  unfold referenceNumerator referenceDenominator
  simp only [prevCoeff_succ]
  rw [show 2 * n - (n + 1) - 1 = n - 2 by omega,
    show n + 1 + 2 = n + 3 by omega]
  have hVn := V_boundary_eq (n := n) hn
  have hVsuccNat := V_boundary_succ_eq_choose (n := n) (by omega)
  have hVsucc : (V n (n + 1) : Rat) = (Nat.choose (2 * n) (n + 2) : Rat) := by
    exact_mod_cast hVsuccNat
  have hcenter := choose_two_mul_center_succ_rat n
  have hsucc := choose_two_mul_center_succ_succ_rat (n := n) (by omega)
  have hsuccClosed :
      (Nat.choose (2 * n) (n + 2) : Rat) =
        ((n : Rat) * ((n : Rat) - 1) / (((n : Rat) + 1) * ((n : Rat) + 2))) *
          (Nat.choose (2 * n) n : Rat) := by
    have hpos1 : (n : Rat) + 1 ≠ 0 := by positivity
    have hpos2 : (n : Rat) + 2 ≠ 0 := by positivity
    field_simp [hpos1, hpos2]
    nlinarith
  have hnminus_two : ((n - 2 : Nat) : Rat) = (n : Rat) - 2 := by
    have hInt : ((n - 2 : Nat) : Int) = (n : Int) - 2 := by omega
    exact_mod_cast hInt
  have hnum := boundaryVThirdNumerator_nonneg_rat hn
  rw [hVn, hVsucc]
  rw [hsuccClosed]
  field_simp
  rw [hnminus_two]
  norm_num at *
  nlinarith

/-- Nat form of the `V` reference bound at the third transition boundary `k = n+1`. -/
theorem V_boundary_third_reference_bound {n : Nat} (hn : 3 <= n) :
    referenceNumerator n (n + 1) * prevCoeff (V n) (n + 1) <=
      referenceDenominator (n + 1) * V n (n + 1) := by
  have h := V_boundary_third_reference_bound_rat (n := n) hn
  exact_mod_cast h

/-- Rat form of the `V` reference bound at the second transition boundary `k = n`. -/
theorem V_boundary_second_reference_bound_rat {n : Nat} (hn : 4 <= n) :
    (referenceNumerator n n : Rat) * (prevCoeff (V n) n : Rat) <=
      (referenceDenominator n : Rat) * (V n n : Rat) := by
  unfold referenceNumerator referenceDenominator
  have hprev : prevCoeff (V n) n = V n (n - 1) := by
    rw [show n = (n - 1) + 1 by omega]
    rfl
  rw [hprev]
  rw [show 2 * n - n - 1 = n - 1 by omega]
  have hpred := V_boundary_pred_eq (n := n) hn
  have hVn := V_boundary_eq (n := n) (by omega)
  have hnminus : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
    have hInt : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
    exact_mod_cast hInt
  have hnum := boundaryVSecondNumerator_nonneg_rat (n := n) (by omega)
  rw [hpred, hVn]
  field_simp
  rw [hnminus]
  norm_num at *
  nlinarith

/-- Nat form of the `V` reference bound at the second transition boundary `k = n`. -/
theorem V_boundary_second_reference_bound {n : Nat} (hn : 4 <= n) :
    referenceNumerator n n * prevCoeff (V n) n <=
      referenceDenominator n * V n n := by
  have h := V_boundary_second_reference_bound_rat (n := n) hn
  exact_mod_cast h

/-- Rat form of the `V` reference bound at the first transition boundary `k = n-1`. -/
theorem V_boundary_first_reference_bound_rat {n : Nat} (hn : 5 <= n) :
    (referenceNumerator n (n - 1) : Rat) * (prevCoeff (V n) (n - 1) : Rat) <=
      (referenceDenominator (n - 1) : Rat) * (V n (n - 1) : Rat) := by
  unfold referenceNumerator referenceDenominator
  have hprev : prevCoeff (V n) (n - 1) = V n (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega]
    rfl
  rw [hprev]
  rw [show 2 * n - (n - 1) - 1 = n by omega,
    show n - 1 + 2 = n + 1 by omega]
  have hpredpred := V_boundary_pred_pred_eq (n := n) hn
  have hpred := V_boundary_pred_eq (n := n) (by omega)
  have hnum := boundaryVFirstNumerator_nonneg_rat (n := n) (by omega)
  rw [hpredpred, hpred]
  field_simp
  norm_num at *
  nlinarith

/-- Nat form of the `V` reference bound at the first transition boundary `k = n-1`. -/
theorem V_boundary_first_reference_bound {n : Nat} (hn : 5 <= n) :
    referenceNumerator n (n - 1) * prevCoeff (V n) (n - 1) <=
      referenceDenominator (n - 1) * V n (n - 1) := by
  have h := V_boundary_first_reference_bound_rat (n := n) hn
  exact_mod_cast h

end ThetaNNNOne
