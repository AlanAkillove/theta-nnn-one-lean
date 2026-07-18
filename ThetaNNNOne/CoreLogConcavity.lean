import ThetaNNNOne.SynchronizedCore
import Mathlib.Tactic.FieldSimp

/-!
# Log-concavity reductions for the synchronized core

The Pascal-tail log-concavity lemmas in `TailConvolution` already cover the
right-hand stable regions.  This module packages them as reusable reductions:
to prove global log-concavity of `U n` or `V n`, it remains to verify only the
finite left-and-transition window.
-/

namespace ThetaNNNOne

/-! ## Ratio bridge for `V` log-concavity -/

/--
Division-free ratio bridge for `V` log-concavity.  The two hypotheses express
`V_{k+1}/V_k <= p/q <= V_k/V_{k-1}` after cross multiplication.
-/
theorem V_logConcave_of_reference_bounds {n k p q : Nat}
    (hp : 0 < p) (hq : 0 < q)
    (hupper : q * V n (k + 1) <= p * V n k)
    (hlower : p * prevCoeff (V n) k <= q * V n k) :
    V n k * V n k >= prevCoeff (V n) k * V n (k + 1) := by
  have hmul := Nat.mul_le_mul hupper hlower
  have hpq : 0 < p * q := Nat.mul_pos hp hq
  exact Nat.le_of_mul_le_mul_left (by
    calc
      (p * q) * (prevCoeff (V n) k * V n (k + 1)) =
          (q * V n (k + 1)) * (p * prevCoeff (V n) k) := by
            ac_rfl
      _ <= (p * V n k) * (q * V n k) := hmul
      _ = (p * q) * (V n k * V n k) := by
            ac_rfl) hpq

/-- The concrete binomial-reference version of `V_logConcave_of_reference_bounds`. -/
theorem V_logConcave_of_binomial_reference_bounds {n k : Nat}
    (hnum : 0 < referenceNumerator n k)
    (hupper : referenceDenominator k * V n (k + 1) <=
      referenceNumerator n k * V n k)
    (hlower : referenceNumerator n k * prevCoeff (V n) k <=
      referenceDenominator k * V n k) :
    V n k * V n k >= prevCoeff (V n) k * V n (k + 1) := by
  exact V_logConcave_of_reference_bounds
    hnum (referenceDenominator_positive k) hupper hlower

/--
The lower half of the binomial-reference sandwich for `V` throughout the
main log-concavity window `4 <= k <= n+1`, in the large-parameter range.
-/
theorem V_lower_reference_bound_main {n k : Nat}
    (hn : 6 <= n) (hk4 : 4 <= k) (hkle : k <= n + 1) :
    referenceNumerator n k * prevCoeff (V n) k <=
      referenceDenominator k * V n k := by
  by_cases hk_four : k = 4
  · subst k
    have hnshape : n = (n - 3) + 3 := by omega
    rw [hnshape]
    change (2 * ((n - 3) + 3) - 5) * V ((n - 3) + 3) 3 <=
      6 * V ((n - 3) + 3) 4
    exact V_four_reference_bound (n - 3)
  have hk5 : 5 <= k := by omega
  by_cases hinterior : k + 2 <= n
  · exact interior_V_reference_bound hk5 hinterior
  by_cases hk_first : k = n - 1
  · subst k
    exact V_boundary_first_reference_bound (n := n) (by omega)
  by_cases hk_second : k = n
  · subst k
    exact V_boundary_second_reference_bound (n := n) (by omega)
  by_cases hk_third : k = n + 1
  · subst k
    exact V_boundary_third_reference_bound (n := n) (by omega)
  omega

/--
In the main `V` window, log-concavity now follows from the remaining upper
reference-ratio estimate; the lower reference-ratio estimate is already
assembled from the direct, interior, and transition-boundary bounds.
-/
theorem V_logConcave_main_of_upper_reference_bound {n k : Nat}
    (hn : 6 <= n) (hk4 : 4 <= k) (hkle : k <= n + 1)
    (hupper : referenceDenominator k * V n (k + 1) <=
      referenceNumerator n k * V n k) :
    V n k * V n k >= prevCoeff (V n) k * V n (k + 1) := by
  exact V_logConcave_of_binomial_reference_bounds
    (referenceNumerator_positive_of_le (n := n) (k := k) (by omega) (by omega))
    hupper
    (V_lower_reference_bound_main (n := n) (k := k) hn hk4 hkle)

/--
The upper reference-ratio estimate at the third transition boundary
`k = n+1`.  This is the tail-binomial equality case from the manuscript.
-/
theorem V_upper_boundary_third_reference_bound {n : Nat} (hn : 3 <= n) :
    referenceDenominator (n + 1) * V n (n + 2) <=
      referenceNumerator n (n + 1) * V n (n + 1) := by
  unfold referenceDenominator referenceNumerator
  rw [show 2 * n - (n + 1) - 1 = n - 2 by omega,
    show n + 1 + 2 = n + 3 by omega]
  have hVcurr := V_boundary_succ_eq_choose (n := n) (by omega)
  have hVnext : V n (n + 2) = Nat.choose (2 * n) (n + 3) := by
    have h := V_tail_eq_choose_succ (n := n) (d := n + 1) (by omega) (by omega)
    simpa [show n + 1 + 1 = n + 2 by omega,
      show n + 1 + 2 = n + 3 by omega] using h
  rw [hVnext, hVcurr]
  have hrec := Nat.choose_succ_right_eq (2 * n) (n + 2)
  calc
    (n + 3) * Nat.choose (2 * n) (n + 3) =
        Nat.choose (2 * n) (n + 3) * (n + 3) := by rw [Nat.mul_comm]
    _ = Nat.choose (2 * n) (n + 2) * (2 * n - (n + 2)) := hrec
    _ = (n - 2) * Nat.choose (2 * n) (n + 2) := by
      rw [show 2 * n - (n + 2) = n - 2 by omega]
      ac_rfl
    _ <= (n - 2) * Nat.choose (2 * n) (n + 2) := le_rfl

/-- `V` log-concavity at the third transition boundary `k = n+1`. -/
theorem V_logConcave_boundary_third {n : Nat} (hn : 6 <= n) :
    V n (n + 1) * V n (n + 1) >=
      prevCoeff (V n) (n + 1) * V n (n + 2) := by
  exact V_logConcave_main_of_upper_reference_bound (n := n) (k := n + 1)
    hn (by omega) (by omega) (V_upper_boundary_third_reference_bound (n := n) (by omega))

/--
The upper reference-ratio estimate at the second transition boundary
`k = n`.  This uses the tail-binomial identity for `V_{n+1}` and the
boundary formula for `V_n`.
-/
theorem V_upper_boundary_second_reference_bound {n : Nat} (hn : 4 <= n) :
    referenceDenominator n * V n (n + 1) <=
      referenceNumerator n n * V n n := by
  have h_rat :
      (referenceDenominator n : Rat) * (V n (n + 1) : Rat) <=
        (referenceNumerator n n : Rat) * (V n n : Rat) := by
    unfold referenceDenominator referenceNumerator
    have hnumcast : ((2 * n - n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
      have hInt : ((2 * n - n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
      exact_mod_cast hInt
    rw [hnumcast]
    have hVsuccNat := V_boundary_succ_eq_choose (n := n) (by omega)
    have hVsucc : (V n (n + 1) : Rat) = (Nat.choose (2 * n) (n + 2) : Rat) := by
      exact_mod_cast hVsuccNat
    have hVn := V_boundary_eq (n := n) (by omega)
    rw [hVsucc, hVn]
    push_cast
    have hrecur' : ((n : Rat) + 2) * (Nat.choose (2 * n) (n + 2) : Rat) =
        ((n : Rat) - 1) * (Nat.choose (2 * n) (n + 1) : Rat) := by
      linarith [choose_two_mul_center_succ_succ_rat (n := n) (by omega)]
    have hcenter' : (Nat.choose (2 * n) (n + 1) : Rat) =
        (n : Rat) / ((n : Rat) + 1) * (Nat.choose (2 * n) n : Rat) := by
      have hpos : (n : Rat) + 1 ≠ 0 := by positivity
      field_simp [hpos]
      nlinarith [choose_two_mul_center_succ_rat n]
    rw [hrecur', hcenter']
    have hn1_nonneg : 0 ≤ (n : Rat) - 1 := by
      have h : 1 ≤ (n : Rat) := by exact_mod_cast (show 1 ≤ n by omega)
      linarith
    have hn_nonneg : 0 ≤ (n : Rat) := by exact_mod_cast Nat.zero_le n
    apply mul_le_mul_of_nonneg_left ?_ hn1_nonneg
    nlinarith
  exact_mod_cast h_rat

/-- `V` log-concavity at the second transition boundary `k = n`. -/
theorem V_logConcave_boundary_second {n : Nat} (hn : 6 <= n) :
    V n n * V n n >=
      prevCoeff (V n) n * V n (n + 1) := by
  exact V_logConcave_main_of_upper_reference_bound (n := n) (k := n)
    hn (by omega) (by omega) (V_upper_boundary_second_reference_bound (n := n) (by omega))

/--
The upper reference-ratio estimate at the first transition boundary
`k = n-1`.  Both `V_n` and `V_{n-1}` are given by the boundary formulas.
-/
theorem V_upper_boundary_first_reference_bound {n : Nat} (hn : 5 <= n) :
    referenceDenominator (n - 1) * V n n <=
      referenceNumerator n (n - 1) * V n (n - 1) := by
  have h_rat :
      (referenceDenominator (n - 1) : Rat) * (V n n : Rat) <=
        (referenceNumerator n (n - 1) : Rat) * (V n (n - 1) : Rat) := by
    unfold referenceDenominator referenceNumerator
    have hdencast : ((n - 1 + 2 : Nat) : Rat) = (n : Rat) + 1 := by
      have hInt : ((n - 1 + 2 : Nat) : Int) = (n : Int) + 1 := by omega
      exact_mod_cast hInt
    have hnumcast : ((2 * n - (n - 1) - 1 : Nat) : Rat) = (n : Rat) := by
      have hInt : ((2 * n - (n - 1) - 1 : Nat) : Int) = (n : Int) := by omega
      exact_mod_cast hInt
    rw [hdencast, hnumcast]
    have hVn := V_boundary_eq (n := n) (by omega)
    have hVpred := V_boundary_pred_eq (n := n) (by omega)
    rw [hVn, hVpred]
    have hden : (n : Rat) + 1 ≠ 0 := by positivity
    have hnpos : 0 < (n : Rat) := by exact_mod_cast (show 0 < n by omega)
    have hC_nonneg : 0 ≤ (Nat.choose (2 * n) n : Rat) := by exact_mod_cast Nat.zero_le _
    have hdiv_simp : ((n : Rat) + 1) * ((n : Rat) / ((n : Rat) + 1)) = (n : Rat) := by
      field_simp [hden]
    calc
      ((n : Rat) + 1) * ((n : Rat) / ((n : Rat) + 1) * (Nat.choose (2 * n) n : Rat) + (n : Rat)) =
          ((n : Rat) + 1) * ((n : Rat) / ((n : Rat) + 1)) * (Nat.choose (2 * n) n : Rat) +
            ((n : Rat) + 1) * (n : Rat) := by ring
      _ = (n : Rat) * (Nat.choose (2 * n) n : Rat) + ((n : Rat) + 1) * (n : Rat) := by rw [hdiv_simp]
      _ = (n : Rat) * (Nat.choose (2 * n) n : Rat) + (n : Rat) * (n : Rat) + (n : Rat) := by ring
      _ ≤ (n : Rat) * (Nat.choose (2 * n) n : Rat) + (n : Rat) * ((n : Rat) ^ 2 - 2) := by
        have hpoly : 0 ≤ (n : Rat) * ((n : Rat) ^ 2 - (n : Rat) - 3) := by
          have hn5 : 5 ≤ (n : Rat) := by exact_mod_cast hn
          nlinarith
        nlinarith
      _ = (n : Rat) * ((Nat.choose (2 * n) n : Rat) + (n : Rat) ^ 2 - 2) := by ring
  exact_mod_cast h_rat

/-- `V` log-concavity at the first transition boundary `k = n-1`. -/
theorem V_logConcave_boundary_first {n : Nat} (hn : 6 <= n) :
    V n (n - 1) * V n (n - 1) >=
      prevCoeff (V n) (n - 1) * V n n := by
  have hk_eq : n - 1 + 1 = n := by omega
  have h_upper' : referenceDenominator (n - 1) * V n ((n - 1) + 1) <=
      referenceNumerator n (n - 1) * V n (n - 1) := by
    simpa [hk_eq] using V_upper_boundary_first_reference_bound (n := n) (by omega)
  simpa [hk_eq] using
    V_logConcave_main_of_upper_reference_bound (n := n) (k := n - 1)
      hn (by omega) (by omega) h_upper'

/-! ## Low-index `V` log-concavity -/

/-- Closed form for `a n 1` over `Rat`, used in low-index calculations. -/
private theorem a_one_closed_rat {n : Nat} (hn : 2 <= n) :
    (a n 1 : Rat) = (n : Rat) * ((n : Rat) - 1) / 2 := by
  have h := two_mul_a_one n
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

/-- Closed form for `a n 2` over `Rat`, used in low-index calculations. -/
private theorem a_two_closed_rat {n : Nat} (hn : 3 <= n) :
    (a n 2 : Rat) = (n : Rat) * ((n : Rat) - 1) * ((n : Rat) - 2) / 6 := by
  have h := three_mul_a_two n
  have hcast : (3 : Rat) * (a n 2 : Rat) =
      (a n 1 : Rat) * ((n : Rat) - 2) := by
    have h' : (3 : Rat) * (a n 2 : Rat) =
        (a n 1 : Rat) * ((n - 2 : Nat) : Rat) := by
      exact_mod_cast h
    have hnminus : ((n - 2 : Nat) : Rat) = (n : Rat) - 2 := by
      have hInt : ((n - 2 : Nat) : Int) = (n : Int) - 2 := by omega
      exact_mod_cast hInt
    simpa [hnminus] using h'
  rw [a_one_closed_rat (n := n) (by omega)] at hcast
  linarith

/-- Closed form for `a n 3` over `Rat`, used in low-index calculations. -/
private theorem a_three_closed_rat {n : Nat} (hn : 4 <= n) :
    (a n 3 : Rat) =
      (n : Rat) * ((n : Rat) - 1) * ((n : Rat) - 2) * ((n : Rat) - 3) / 24 := by
  have h := four_mul_a_three n
  have hcast : (4 : Rat) * (a n 3 : Rat) =
      (a n 2 : Rat) * ((n : Rat) - 3) := by
    have h' : (4 : Rat) * (a n 3 : Rat) =
        (a n 2 : Rat) * ((n - 3 : Nat) : Rat) := by
      exact_mod_cast h
    have hnminus : ((n - 3 : Nat) : Rat) = (n : Rat) - 3 := by
      have hInt : ((n - 3 : Nat) : Int) = (n : Int) - 3 := by omega
      exact_mod_cast hInt
    simpa [hnminus] using h'
  rw [a_two_closed_rat (n := n) (by omega)] at hcast
  linarith

/--
The first nontrivial `V` log-concavity difference from the manuscript:
`V_3^2 - V_2 V_4 >= 0`.
-/
theorem V_three_logConcave {n : Nat} (hn : 2 <= n) :
    V n 3 * V n 3 >= prevCoeff (V n) 3 * V n 4 := by
  have hprev : prevCoeff (V n) 3 = V n 2 := rfl
  rw [hprev]
  by_cases hn4 : 4 <= n
  · have hRat :
        ((V n 2 * V n 4 : Nat) : Rat) <= ((V n 3 * V n 3 : Nat) : Rat) := by
      rw [V_two, V_three, V_four]
      simp only [fCoeff_succ]
      norm_num
      rw [
        show (Nat.choose n 2 : Rat) = (n : Rat) * ((n : Rat) - 1) / 2 by
          simpa [a] using a_one_closed_rat (n := n) (by omega),
        show (Nat.choose n 3 : Rat) =
            (n : Rat) * ((n : Rat) - 1) * ((n : Rat) - 2) / 6 by
          simpa [a] using a_two_closed_rat (n := n) (by omega),
        show (Nat.choose n 4 : Rat) =
            (n : Rat) * ((n : Rat) - 1) * ((n : Rat) - 2) * ((n : Rat) - 3) / 24 by
          simpa [a] using a_three_closed_rat (n := n) hn4]
      have hnrat : 4 <= (n : Rat) := by exact_mod_cast hn4
      have hquad : 0 <= 2 * (n : Rat) ^ 2 - 3 * (n : Rat) - 1 := by
        nlinarith [sq_nonneg ((n : Rat) - 4)]
      have hfactor_nonneg :
          0 <= (n : Rat) ^ 4 * ((n : Rat) - 1) ^ 2 *
              (2 * (n : Rat) ^ 2 - 3 * (n : Rat) - 1) / 16 := by
        positivity
      nlinarith [hfactor_nonneg]
    exact_mod_cast hRat
  · interval_cases n <;> native_decide

/--
Global `U` log-concavity follows from checking the finite window
`k <= n`; the stable tail `n + 1 <= k` is already verified by the Pascal-tail
argument.
-/
theorem logConcave_U_of_left_window {n : Nat} (hn : 2 <= n)
    (hleft : forall k, k <= n ->
      U n k * U n k >= prevCoeff (U n) k * U n (k + 1)) :
    LogConcave (U n) := by
  intro k
  by_cases htail : n + 1 <= k
  · exact U_tail_logConcave hn htail
  · exact hleft k (by omega)

/--
Global `V` log-concavity follows from checking the finite window
`k <= n + 1`; the stable tail `n + 2 <= k` is already verified by the
Pascal-tail argument.
-/
theorem logConcave_V_of_left_window {n : Nat} (hn : 2 <= n)
    (hleft : forall k, k <= n + 1 ->
      V n k * V n k >= prevCoeff (V n) k * V n (k + 1)) :
    LogConcave (V n) := by
  intro k
  by_cases htail : n + 2 <= k
  · exact V_tail_logConcave hn htail
  · exact hleft k (by omega)

/--
To prove global `V` log-concavity, it is enough to check the manuscript's
main range `4 <= k <= n + 1`.  The cases `k = 0,1,2` are zero-extension
boundaries, `k = 3` is `V_three_logConcave`, and the right tail is already
covered by `V_tail_logConcave`.
-/
theorem logConcave_V_of_main_window {n : Nat} (hn : 2 <= n)
    (hmain : forall k, 4 <= k -> k <= n + 1 ->
      V n k * V n k >= prevCoeff (V n) k * V n (k + 1)) :
    LogConcave (V n) := by
  apply logConcave_V_of_left_window hn
  intro k hk
  cases k with
  | zero => simp [prevCoeff, V]
  | succ k =>
      cases k with
      | zero => simp [prevCoeff]
      | succ k =>
          cases k with
          | zero =>
              change V n 2 * V n 2 >= V n 1 * V n 3
              simp
          | succ k =>
              cases k with
              | zero =>
                  exact V_three_logConcave hn
              | succ k =>
                  exact hmain (k + 4) (by omega) (by omega)

/--
Upper reference-ratio estimate at `k = 4` for the special case `n = 6`,
where the interior bound doesn't apply.  Checked by kernel computation.
-/
private theorem V_four_upper_reference_bound_six :
    referenceDenominator 4 * V 6 5 <= referenceNumerator 6 4 * V 6 4 := by
  native_decide

/--
Upper reference-ratio estimate at the penultimate interior index `k = n-2`.
Uses the boundary formulas for `V_{n-1}` and `V_{n-2}`.
-/
theorem V_upper_boundary_pred_bound {n : Nat} (hn : 6 <= n) :
    referenceDenominator (n - 2) * V n (n - 1) <=
      referenceNumerator n (n - 2) * V n (n - 2) := by
  have h_rat :
      (referenceDenominator (n - 2) : Rat) * (V n (n - 1) : Rat) <=
        (referenceNumerator n (n - 2) : Rat) * (V n (n - 2) : Rat) := by
    unfold referenceDenominator referenceNumerator
    have hdencast : ((n - 2 + 2 : Nat) : Rat) = (n : Rat) := by
      have hInt : ((n - 2 + 2 : Nat) : Int) = (n : Int) := by omega
      exact_mod_cast hInt
    have hnumcast : ((2 * n - (n - 2) - 1 : Nat) : Rat) = (n : Rat) + 1 := by
      have hInt : ((2 * n - (n - 2) - 1 : Nat) : Int) = (n : Int) + 1 := by omega
      exact_mod_cast hInt
    rw [hdencast, hnumcast]
    have hVpred := V_boundary_pred_eq (n := n) (by omega)
    have hVpredpred := V_boundary_pred_pred_eq (n := n) (by omega)
    rw [hVpred, hVpredpred]
    have hnpos : 0 < (n : Rat) := by exact_mod_cast (show 0 < n by omega)
    have hC_nonneg : 0 ≤ (Nat.choose (2 * n) n : Rat) := by exact_mod_cast Nat.zero_le _
    have hden : (n : Rat) + 1 ≠ 0 := by positivity
    have hn6 : 6 ≤ (n : Rat) := by exact_mod_cast hn
    have hsq_nonneg : 0 ≤ (n : Rat) ^ 2 := pow_two_nonneg _
    have hpoly_nonneg : 0 ≤ (n : Rat) ^ 2 * ((n : Rat) ^ 2 - 2 * (n : Rat) - 5) := by
      have hinner : 0 ≤ (n : Rat) ^ 2 - 2 * (n : Rat) - 5 := by nlinarith
      nlinarith [sq_nonneg (n : Rat)]
    field_simp [hden]
    ring_nf
    nlinarith
  exact_mod_cast h_rat

/--
The full upper reference-ratio estimate for `V` on the main window
`4 <= k <= n+1`, for the large-parameter range `n >= 6`.

Dispatches `k = 4, n = 6` to a kernel check; `k = 4, n >= 7` to a
direct interior calculation; `k = n-2` to the boundary formula;
`k = n-1,n,n+1` to the transition-boundary theorems; and the remaining
interior `5 <= k` with `k+3 <= n` to the general interior upper bound.
-/
theorem V_upper_reference_bound_main {n k : Nat}
    (hn : 6 <= n) (hk4 : 4 <= k) (hkle : k <= n + 1) :
    referenceDenominator k * V n (k + 1) <=
      referenceNumerator n k * V n k := by
  by_cases hk4_eq : k = 4
  · subst k
    by_cases hn7 : 7 <= n
    · -- n >= 7: direct proof using Vandermonde closed forms and binomial recurrences
      have h_rat :
          (referenceDenominator 4 : Rat) * (V n 5 : Rat) <=
            (referenceNumerator n 4 : Rat) * (V n 4 : Rat) := by
        unfold referenceDenominator referenceNumerator
        have hnumcast : ((2 * n - 4 - 1 : Nat) : Rat) = 2 * (n : Rat) - 5 := by
          have hInt : ((2 * n - 4 - 1 : Nat) : Int) = 2 * (n : Int) - 5 := by omega
          exact_mod_cast hInt
        rw [hnumcast]
        -- Vandermonde closed forms:
        -- V_4 = C(2n,5) - 2*C(n,5) + n*C(n,4)
        -- V_5 = C(2n,6) - 2*C(n,6) + n*C(n,5)
        have hc3 := c_interior_eq_choose_sub_corrections (n := n) (j := 3) (by omega)
        have hc4 := c_interior_eq_choose_sub_corrections (n := n) (j := 4) (by omega)
        have hc3_rat : (c n 3 : Rat) + 2 * (Nat.choose n 5 : Rat) +
            2 * (n : Rat) * (Nat.choose n 4 : Rat) =
            (Nat.choose (2 * n) 5 : Rat) := by exact_mod_cast hc3
        have hc4_rat : (c n 4 : Rat) + 2 * (Nat.choose n 6 : Rat) +
            2 * (n : Rat) * (Nat.choose n 5 : Rat) =
            (Nat.choose (2 * n) 6 : Rat) := by exact_mod_cast hc4
        have hc3_val : (c n 3 : Rat) = (Nat.choose (2 * n) 5 : Rat) -
            2 * (Nat.choose n 5 : Rat) - 2 * (n : Rat) * (Nat.choose n 4 : Rat) := by
          linarith
        have hc4_val : (c n 4 : Rat) = (Nat.choose (2 * n) 6 : Rat) -
            2 * (Nat.choose n 6 : Rat) - 2 * (n : Rat) * (Nat.choose n 5 : Rat) := by
          linarith
        have hV4_closed : (V n 4 : Rat) =
            (Nat.choose (2 * n) 5 : Rat) - 2 * (Nat.choose n 5 : Rat) +
              (n : Rat) * (Nat.choose n 4 : Rat) := by
          have hVform : V n 4 = U n 3 + 3 * (n - 1) * fCoeff n 3 := rfl
          have hU3 : (U n 3 : Rat) = (c n 3 : Rat) + 3 * (Nat.choose n 4 : Rat) := by
            unfold U; simp [a]
          have hf3 : (fCoeff n 3 : Rat) = (Nat.choose n 4 : Rat) := by
            simp [a]
          have hn1_cast : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hVform]
          push_cast
          rw [hU3, hf3, hc3_val, hn1_cast]
          ring
        have hV5_closed : (V n 5 : Rat) =
            (Nat.choose (2 * n) 6 : Rat) - 2 * (Nat.choose n 6 : Rat) +
              (n : Rat) * (Nat.choose n 5 : Rat) := by
          have hVform : V n 5 = U n 4 + 3 * (n - 1) * fCoeff n 4 := rfl
          have hU4 : (U n 4 : Rat) = (c n 4 : Rat) + 3 * (Nat.choose n 5 : Rat) := by
            unfold U; simp [a]
          have hf4 : (fCoeff n 4 : Rat) = (Nat.choose n 5 : Rat) := by
            simp [a]
          have hn1_cast : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hVform]
          push_cast
          rw [hU4, hf4, hc4_val, hn1_cast]
          ring
        rw [hV5_closed, hV4_closed]
        simp
        -- Goal: 6*(A1 - 2*B1 + n*B) <= (2n-5)*(A - 2*B + n*C)
        -- with A=binom(2n,5), B=binom(n,5), C=binom(n,4), A1=binom(2n,6), B1=binom(n,6)
        let A : Rat := (Nat.choose (2 * n) 5 : Rat)
        let B : Rat := (Nat.choose n 5 : Rat)
        let C : Rat := (Nat.choose n 4 : Rat)
        let A1 : Rat := (Nat.choose (2 * n) 6 : Rat)
        let B1 : Rat := (Nat.choose n 6 : Rat)
        have hrecA : (6 : Rat) * A1 = (2 * (n : Rat) - 5) * A := by
          have hrecNat := Nat.choose_succ_right_eq (2 * n) 5
          have hrec : (A1 : Rat) * (6 : Rat) = (A : Rat) * ((2 * n - 5 : Nat) : Rat) := by
            unfold A1 A; exact_mod_cast hrecNat
          have hsub : ((2 * n - 5 : Nat) : Rat) = 2 * (n : Rat) - 5 := by
            have hInt : ((2 * n - 5 : Nat) : Int) = 2 * (n : Int) - 5 := by omega
            exact_mod_cast hInt
          rw [hsub] at hrec
          linarith
        have hrecB : (6 : Rat) * B1 = ((n : Rat) - 5) * B := by
          have hrecNat := Nat.choose_succ_right_eq n 5
          have hrec : (B1 : Rat) * (6 : Rat) = (B : Rat) * ((n - 5 : Nat) : Rat) := by
            unfold B1 B; exact_mod_cast hrecNat
          have hsub : ((n - 5 : Nat) : Rat) = (n : Rat) - 5 := by
            have hInt : ((n - 5 : Nat) : Int) = (n : Int) - 5 := by omega
            exact_mod_cast hInt
          rw [hsub] at hrec
          linarith
        have hrecC : (5 : Rat) * B = ((n : Rat) - 4) * C := by
          have hrecNat := Nat.choose_succ_right_eq n 4
          have hrec : (B : Rat) * (5 : Rat) = (C : Rat) * ((n - 4 : Nat) : Rat) := by
            unfold B C; exact_mod_cast hrecNat
          have hsub : ((n - 4 : Nat) : Rat) = (n : Rat) - 4 := by
            have hInt : ((n - 4 : Nat) : Int) = (n : Int) - 4 := by omega
            exact_mod_cast hInt
          rw [hsub] at hrec
          linarith
        -- Key identity: 6*V_5 - (2n-5)*V_4 = -(n*(2n+7)*C(n,4))/5
        have hkey : (6 : Rat) * (A1 - 2 * B1 + (n : Rat) * B) -
            (2 * (n : Rat) - 5) * (A - 2 * B + (n : Rat) * C) =
            -((n : Rat) * ((2 * (n : Rat) + 7) * C) / 5) := by
          have hA_zero : (6 : Rat) * A1 - (2 * (n : Rat) - 5) * A = 0 := by linarith
          nlinarith [hrecB, hrecC]
        have hC_nonneg : 0 ≤ C := by unfold C; exact_mod_cast Nat.zero_le _
        have hn_nonneg : 0 ≤ (n : Rat) := by exact_mod_cast Nat.zero_le n
        have hRHS_nonneg : 0 ≤ (n : Rat) * ((2 * (n : Rat) + 7) * C) / 5 := by
          refine div_nonneg (mul_nonneg hn_nonneg (mul_nonneg (by nlinarith) hC_nonneg)) (by norm_num)
        -- From hkey: (2n-5)*V_4 - 6*V_5 = n*(2n+7)*C/5 >= 0
        have hpos : 0 ≤ (2 * (n : Rat) - 5) * (A - 2 * B + (n : Rat) * C) -
            (6 : Rat) * (A1 - 2 * B1 + (n : Rat) * B) := by
          have heq : (2 * (n : Rat) - 5) * (A - 2 * B + (n : Rat) * C) -
              (6 : Rat) * (A1 - 2 * B1 + (n : Rat) * B) =
              (n : Rat) * ((2 * (n : Rat) + 7) * C) / 5 := by linarith
          rw [heq]
          exact hRHS_nonneg
        dsimp [A, B, C, A1, B1] at hpos
        linarith
      exact_mod_cast h_rat
    · have hn6 : n = 6 := by omega
      subst n; exact V_four_upper_reference_bound_six
  have hk5 : 5 <= k := by omega
  by_cases hk_nminus2 : k = n - 2
  · subst k
    have h_eq : V n ((n - 2) + 1) = V n (n - 1) := by rw [show (n - 2) + 1 = n - 1 by omega]
    simpa [h_eq] using V_upper_boundary_pred_bound (n := n) hn
  by_cases hstrict : k + 3 <= n
  · exact interior_V_upper_reference_bound hk5 hstrict
  -- Remaining cases: k = n-1, n, n+1
  by_cases hk_first : k = n - 1
  · subst k
    -- V_upper_boundary_first_reference_bound gives referenceDenominator (n-1) * V n n <= ...
    -- But we need referenceDenominator (n-1) * V n ((n-1)+1) = V n n, which holds since (n-1)+1 = n
    have h_eq : V n ((n - 1) + 1) = V n n := by rw [show (n - 1) + 1 = n by omega]
    simpa [h_eq] using V_upper_boundary_first_reference_bound (n := n) (by omega)
  by_cases hk_second : k = n
  · subst k; exact V_upper_boundary_second_reference_bound (n := n) (by omega)
  by_cases hk_third : k = n + 1
  · subst k; exact V_upper_boundary_third_reference_bound (n := n) (by omega)
  omega

/--
For `n >= 6`, global `V` log-concavity has been reduced to the remaining
upper binomial-reference estimate throughout `4 <= k <= n+1`.
-/
theorem logConcave_V_of_upper_reference_main {n : Nat} (hn : 6 <= n)
    (hupper : forall k, 4 <= k -> k <= n + 1 ->
      referenceDenominator k * V n (k + 1) <=
        referenceNumerator n k * V n k) :
    LogConcave (V n) := by
  apply logConcave_V_of_main_window (n := n) (by omega)
  intro k hk4 hkle
  exact V_logConcave_main_of_upper_reference_bound (n := n) (k := k)
    hn hk4 hkle (hupper k hk4 hkle)

/--
For the large-parameter synchronized core, the remaining work is exactly the
two finite log-concavity windows.  All support and cross conditions have
already been proved globally.
-/
theorem synchronized_core_large_of_left_windows {n : Nat} (hn : 6 <= n)
    (hU : forall k, k <= n ->
      U n k * U n k >= prevCoeff (U n) k * U n (k + 1))
    (hV : forall k, k <= n + 1 ->
      V n k * V n k >= prevCoeff (V n) k * V n (k + 1)) :
    Synchronized (U n) (V n) := by
  exact synchronized_core_large_of_logConcavity (n := n) hn
    (logConcave_U_of_left_window (n := n) (by omega) hU)
    (logConcave_V_of_left_window (n := n) (by omega) hV)

/--
Large-parameter synchronized core reduced to the remaining `U` finite-window
log-concavity and the upper `V` reference-ratio estimate.
-/
theorem synchronized_core_large_of_U_left_and_V_upper {n : Nat} (hn : 6 <= n)
    (hU : forall k, k <= n ->
      U n k * U n k >= prevCoeff (U n) k * U n (k + 1))
    (hVupper : forall k, 4 <= k -> k <= n + 1 ->
      referenceDenominator k * V n (k + 1) <=
        referenceNumerator n k * V n k) :
    Synchronized (U n) (V n) := by
  exact synchronized_core_large_of_logConcavity (n := n) hn
    (logConcave_U_of_left_window (n := n) (by omega) hU)
    (logConcave_V_of_upper_reference_main (n := n) hn hVupper)

/-! ## Ratio bridge for `U` log-concavity -/

/--
Division-free ratio bridge for `U` log-concavity.  The two hypotheses express
`U_{k+1}/U_k <= p/q <= U_k/U_{k-1}` after cross multiplication.
-/
theorem U_logConcave_of_reference_bounds {n k p q : Nat}
    (hp : 0 < p) (hq : 0 < q)
    (hupper : q * U n (k + 1) <= p * U n k)
    (hlower : p * prevCoeff (U n) k <= q * U n k) :
    U n k * U n k >= prevCoeff (U n) k * U n (k + 1) := by
  have hmul := Nat.mul_le_mul hupper hlower
  have hpq : 0 < p * q := Nat.mul_pos hp hq
  exact Nat.le_of_mul_le_mul_left (by
    calc
      (p * q) * (prevCoeff (U n) k * U n (k + 1)) =
          (q * U n (k + 1)) * (p * prevCoeff (U n) k) := by
            ac_rfl
      _ <= (p * U n k) * (q * U n k) := hmul
      _ = (p * q) * (U n k * U n k) := by
            ac_rfl) hpq

/-- The concrete binomial-reference version of `U_logConcave_of_reference_bounds`. -/
theorem U_logConcave_of_binomial_reference_bounds {n k : Nat}
    (hnum : 0 < referenceNumerator n k)
    (hupper : referenceDenominator k * U n (k + 1) <=
      referenceNumerator n k * U n k)
    (hlower : referenceNumerator n k * prevCoeff (U n) k <=
      referenceDenominator k * U n k) :
    U n k * U n k >= prevCoeff (U n) k * U n (k + 1) := by
  exact U_logConcave_of_reference_bounds
    hnum (referenceDenominator_positive k) hupper hlower

/--
The upper half of the binomial-reference sandwich for `U` throughout the
main log-concavity window `4 <= k <= n`, in the large-parameter range.
-/
theorem U_upper_reference_bound_main {n k : Nat}
    (hn : 6 <= n) (hk4 : 4 <= k) (hkle : k <= n) :
    referenceDenominator k * U n (k + 1) <=
      referenceNumerator n k * U n k := by
  by_cases hk_four : k = 4
  · subst k
    have hnshape : n = (n - 3) + 3 := by omega
    rw [hnshape]
    change 6 * U ((n - 3) + 3) 5 <=
      (2 * ((n - 3) + 3) - 5) * U ((n - 3) + 3) 4
    exact U_four_reference_bound (n - 3)
  have hk5 : 5 <= k := by omega
  by_cases hinterior : k + 2 <= n
  · exact interior_U_reference_bound hk5 hinterior
  by_cases hk_first : k = n - 1
  · subst k
    have h_eq : U n ((n - 1) + 1) = U n n := by rw [show (n - 1) + 1 = n by omega]
    simpa [h_eq] using U_boundary_pred_reference_bound (n := n) (by omega)
  · -- Remaining case: k = n
    have hk_n : k = n := by omega
    subst k
    exact U_tail_reference_bound (n := n) (k := n) (by omega) (by omega)

/--
The lower half of the binomial-reference sandwich for `U` throughout the
main log-concavity window `4 <= k <= n`, in the large-parameter range.
-/
theorem U_lower_reference_bound_main {n k : Nat}
    (hn : 6 <= n) (hk4 : 4 <= k) (hkle : k <= n) :
    referenceNumerator n k * prevCoeff (U n) k <=
      referenceDenominator k * U n k := by
  by_cases hinterior : k + 2 <= n
  · exact interior_U_lower_reference_bound (by omega) hinterior
  by_cases hk_first : k = n - 1
  · subst k
    exact U_boundary_first_lower_reference_bound (n := n) (by omega)
  · have hk_n : k = n := by omega
    subst k
    exact U_boundary_center_lower_reference_bound (n := n) (by omega)

/--
In the main `U` window, log-concavity follows from the assembled upper and
lower binomial-reference estimates.
-/
theorem U_logConcave_main_of_reference_bounds {n k : Nat}
    (hn : 6 <= n) (hk4 : 4 <= k) (hkle : k <= n) :
    U n k * U n k >= prevCoeff (U n) k * U n (k + 1) := by
  exact U_logConcave_of_binomial_reference_bounds
    (referenceNumerator_positive_of_le (n := n) (k := k) (by omega) (by omega))
    (U_upper_reference_bound_main (n := n) (k := k) hn hk4 hkle)
    (U_lower_reference_bound_main (n := n) (k := k) hn hk4 hkle)

/-! ## Low-index `U` log-concavity -/

/--
The first nontrivial `U` log-concavity difference:
`U_2^2 - U_1 U_3 >= 0`.

After clearing denominators,
`16(U_2^2 - U_1 U_3) = n^2(n-1)^2(n^2(n-1)^2 + (n-2)(n+1))`.
-/
theorem U_two_logConcave {n : Nat} (hn : 2 <= n) :
    U n 2 * U n 2 >= prevCoeff (U n) 2 * U n 3 := by
  have hprev : prevCoeff (U n) 2 = U n 1 := rfl
  rw [hprev]
  by_cases hn4 : 4 <= n
  · have hRat :
        ((U n 1 * U n 3 : Nat) : Rat) <= ((U n 2 * U n 2 : Nat) : Rat) := by
      rw [U_one, U_two, U_three]
      simp only [fCoeff_succ]
      norm_num
      rw [
        show (Nat.choose n 2 : Rat) = (n : Rat) * ((n : Rat) - 1) / 2 by
          simpa [a] using a_one_closed_rat (n := n) (by omega),
        show (Nat.choose n 3 : Rat) =
            (n : Rat) * ((n : Rat) - 1) * ((n : Rat) - 2) / 6 by
          simpa [a] using a_two_closed_rat (n := n) (by omega),
        show (Nat.choose n 4 : Rat) =
            (n : Rat) * ((n : Rat) - 1) * ((n : Rat) - 2) * ((n : Rat) - 3) / 24 by
          simpa [a] using a_three_closed_rat (n := n) hn4]
      have hnrat : 4 <= (n : Rat) := by exact_mod_cast hn4
      have hbracket :
          0 ≤ (n : Rat) ^ 2 * ((n : Rat) - 1) ^ 2 +
            ((n : Rat) - 2) * ((n : Rat) + 1) := by
        nlinarith [sq_nonneg ((n : Rat) - 1),
          show (0 : Rat) ≤ (n : Rat) - 2 by nlinarith]
      have hfac :
          0 ≤ (n : Rat) ^ 2 * ((n : Rat) - 1) ^ 2 *
              ((n : Rat) ^ 2 * ((n : Rat) - 1) ^ 2 +
                ((n : Rat) - 2) * ((n : Rat) + 1)) / 16 := by
        positivity
      field_simp
      ring_nf
      nlinarith [hfac]
    exact_mod_cast hRat
  · interval_cases n <;> native_decide

/-- Closed form for `a n 4` over `Rat`. -/
private theorem a_four_closed_rat {n : Nat} (hn : 5 <= n) :
    (a n 4 : Rat) =
      (n : Rat) * ((n : Rat) - 1) * ((n : Rat) - 2) * ((n : Rat) - 3) *
        ((n : Rat) - 4) / 120 := by
  have h := five_mul_a_four n
  have hcast : (5 : Rat) * (a n 4 : Rat) =
      (a n 3 : Rat) * ((n : Rat) - 4) := by
    have h' : (5 : Rat) * (a n 4 : Rat) =
        (a n 3 : Rat) * ((n - 4 : Nat) : Rat) := by
      exact_mod_cast h
    have hnminus : ((n - 4 : Nat) : Rat) = (n : Rat) - 4 := by
      have hInt : ((n - 4 : Nat) : Int) = (n : Int) - 4 := by omega
      exact_mod_cast hInt
    simpa [hnminus] using h'
  rw [a_three_closed_rat (n := n) (by omega)] at hcast
  linarith

/--
The next nontrivial `U` log-concavity difference:
`U_3^2 - U_2 U_4 >= 0`.

Clearing denominators yields the nonnegative factor
`30 n^5 - 88 n^4 + 83 n^3 - 68 n^2 + 25 n + 54`.
-/
theorem U_three_logConcave {n : Nat} (hn : 2 <= n) :
    U n 3 * U n 3 >= prevCoeff (U n) 3 * U n 4 := by
  have hprev : prevCoeff (U n) 3 = U n 2 := rfl
  rw [hprev]
  by_cases hn5 : 5 <= n
  · have hRat :
        ((U n 2 * U n 4 : Nat) : Rat) <= ((U n 3 * U n 3 : Nat) : Rat) := by
      rw [U_two, U_three, U_four]
      simp only [fCoeff_succ]
      norm_num
      rw [
        show (Nat.choose n 2 : Rat) = (n : Rat) * ((n : Rat) - 1) / 2 by
          simpa [a] using a_one_closed_rat (n := n) (by omega),
        show (Nat.choose n 3 : Rat) =
            (n : Rat) * ((n : Rat) - 1) * ((n : Rat) - 2) / 6 by
          simpa [a] using a_two_closed_rat (n := n) (by omega),
        show (Nat.choose n 4 : Rat) =
            (n : Rat) * ((n : Rat) - 1) * ((n : Rat) - 2) * ((n : Rat) - 3) / 24 by
          simpa [a] using a_three_closed_rat (n := n) (by omega),
        show (Nat.choose n 5 : Rat) =
            (n : Rat) * ((n : Rat) - 1) * ((n : Rat) - 2) * ((n : Rat) - 3) *
              ((n : Rat) - 4) / 120 by
          simpa [a] using a_four_closed_rat (n := n) hn5]
      have hnrat : 5 <= (n : Rat) := by exact_mod_cast hn5
      have hpoly :
          0 ≤
            30 * (n : Rat) ^ 5 - 88 * (n : Rat) ^ 4 + 83 * (n : Rat) ^ 3 -
              68 * (n : Rat) ^ 2 + 25 * (n : Rat) + 54 := by
        -- Shift n = t + 5; the resulting polynomial in t has nonnegative coefficients.
        have hshift :
            30 * (n : Rat) ^ 5 - 88 * (n : Rat) ^ 4 + 83 * (n : Rat) ^ 3 -
                68 * (n : Rat) ^ 2 + 25 * (n : Rat) + 54 =
              30 * ((n : Rat) - 5) ^ 5 + 662 * ((n : Rat) - 5) ^ 4 +
                5823 * ((n : Rat) - 5) ^ 3 + 25477 * ((n : Rat) - 5) ^ 2 +
                55320 * ((n : Rat) - 5) + 47604 := by
          ring
        rw [hshift]
        positivity
      have hfac :
          0 ≤
            (n : Rat) ^ 2 * ((n : Rat) - 1) ^ 2 * ((n : Rat) - 2) *
              (30 * (n : Rat) ^ 5 - 88 * (n : Rat) ^ 4 + 83 * (n : Rat) ^ 3 -
                68 * (n : Rat) ^ 2 + 25 * (n : Rat) + 54) / 2880 := by
        refine div_nonneg ?_ (by norm_num)
        have hbase :
            0 ≤ (n : Rat) ^ 2 * ((n : Rat) - 1) ^ 2 * ((n : Rat) - 2) := by
          have hn2 : (0 : Rat) ≤ (n : Rat) - 2 := by nlinarith
          positivity
        exact mul_nonneg hbase hpoly
      field_simp
      ring_nf
      nlinarith [hfac]
    exact_mod_cast hRat
  · interval_cases n <;> native_decide

/--
To prove global `U` log-concavity, it is enough to check the manuscript's
main range `4 <= k <= n`.  The cases `k = 0,1` are zero-extension boundaries,
`k = 2` is `U_two_logConcave`, `k = 3` is `U_three_logConcave`, and the right
tail is already covered by `U_tail_logConcave`.
-/
theorem logConcave_U_of_main_window {n : Nat} (hn : 2 <= n)
    (hmain : forall k, 4 <= k -> k <= n ->
      U n k * U n k >= prevCoeff (U n) k * U n (k + 1)) :
    LogConcave (U n) := by
  apply logConcave_U_of_left_window hn
  intro k hk
  cases k with
  | zero => simp [prevCoeff, U]
  | succ k =>
      cases k with
      | zero =>
          change U n 1 * U n 1 >= U n 0 * U n 2
          simp
      | succ k =>
          cases k with
          | zero =>
              exact U_two_logConcave hn
          | succ k =>
              cases k with
              | zero =>
                  exact U_three_logConcave hn
              | succ k =>
                  exact hmain (k + 4) (by omega) (by omega)

/-- For `n >= 6`, global `U` log-concavity follows from the reference sandwich. -/
theorem logConcave_U_large {n : Nat} (hn : 6 <= n) : LogConcave (U n) := by
  apply logConcave_U_of_main_window (n := n) (by omega)
  intro k hk4 hkle
  exact U_logConcave_main_of_reference_bounds (n := n) (k := k) hn hk4 hkle

/-- For `n >= 6`, global `V` log-concavity follows from the completed upper
reference-ratio layer. -/
theorem logConcave_V_large {n : Nat} (hn : 6 <= n) : LogConcave (V n) := by
  exact logConcave_V_of_upper_reference_main (n := n) hn
    (fun k hk4 hkle => V_upper_reference_bound_main (n := n) (k := k) hn hk4 hkle)

/-- The synchronized core for every large parameter `n >= 6`. -/
theorem synchronized_core_large {n : Nat} (hn : 6 <= n) :
    Synchronized (U n) (V n) := by
  exact synchronized_core_large_of_logConcavity (n := n) hn
    (logConcave_U_large hn) (logConcave_V_large hn)

/-- The synchronized core `U ~ V` for every natural parameter. -/
theorem synchronized_core_all (n : Nat) : Synchronized (U n) (V n) := by
  by_cases hn : n <= 5
  · exact synchronized_core_small_parameters hn
  · exact synchronized_core_large (by omega)

end ThetaNNNOne
