import ThetaNNNOne.BoundarySecondCross
import Mathlib.Tactic.FieldSimp

/-!
# Interior reference-ratio estimates for the second synchronized cross

This module starts the formalization of the manuscript's remaining interior
window `5 <= k <= n-2`.  The first lemmas record the division-free algebraic
content of the displayed `P(k,s)` and `Q(k,s)` estimates before they are
connected to the concrete convolution coefficients.
-/

namespace ThetaNNNOne

private theorem range_succ_append (m : Nat) :
    List.range (m + 1) = List.range m ++ [m] := by
  simpa using (List.range_succ : List.range (m + 1) = List.range m ++ [m])

private theorem range_succ_shift (m : Nat) :
    List.range (m + 1) = 0 :: (List.range m).map (fun i => i + 1) := by
  simpa using (List.range_succ_eq_map :
    List.range (m + 1) = 0 :: (List.range m).map Nat.succ)

private theorem range_tail_four (d : Nat) :
    List.range (d + 5) =
      0 :: 1 :: (List.range (d + 1)).map (fun i => i + 2) ++ [d + 3, d + 4] := by
  rw [show d + 5 = (d + 4) + 1 by omega, range_succ_shift,
    show d + 4 = (d + 3) + 1 by omega, range_succ_shift,
    range_succ_append (d + 2), range_succ_append (d + 1)]
  simp [List.map_append, Nat.add_assoc]

private theorem range_interior_six {k : Nat} (hk : 5 <= k) :
    List.range (k + 1) =
      0 :: 1 :: 2 :: (List.range (k - 5)).map (fun i => i + 3) ++ [k - 2, k - 1, k] := by
  have hshape : k + 1 = (k - 5) + 6 := by omega
  rw [hshape, show (k - 5) + 6 = ((k - 5) + 5) + 1 by omega, range_succ_append,
    range_tail_four (k - 5)]
  rw [show List.map (fun i => i + 2) (List.range (k - 5 + 1)) =
      2 :: (List.range (k - 5)).map (fun i => i + 3) by
    rw [show k - 5 + 1 = (k - 5) + 1 by rfl, range_succ_shift]
    simp]
  simp [show k - 5 + 3 = k - 2 by omega,
    show k - 5 + 4 = k - 1 by omega, show k - 5 + 5 = k by omega]

private theorem range_V_retained {k : Nat} (hk : 5 <= k) :
    List.range (k - 1) =
      0 :: 1 :: (List.range (k - 5)).map (fun i => i + 2) ++ [k - 3, k - 2] := by
  rw [show k - 1 = (k - 2) + 1 by omega, range_succ_append,
    show k - 2 = (k - 3) + 1 by omega, range_succ_append,
    show k - 3 = (k - 4) + 1 by omega, range_succ_shift,
    show k - 4 = (k - 5) + 1 by omega, range_succ_shift]
  simp [show k - 5 + 2 = k - 3 by omega]

private theorem range_interior_middle {j : Nat} (hj : 2 <= j) :
    List.range (j + 1) =
      0 :: (List.range (j - 1)).map (fun i => i + 1) ++ [j] := by
  rw [range_succ_append j]
  rw [show j = (j - 1) + 1 by omega, range_succ_shift (j - 1)]
  simp [show j - 1 + 1 = j by omega]

private theorem range_vandermonde_interior {j : Nat} (hj : 2 <= j) :
    List.range (j + 3) =
      0 :: 1 :: (List.range (j - 1)).map (fun i => i + 2) ++ [j + 1, j + 2] := by
  have hshape : j + 3 = (j - 2) + 5 := by omega
  rw [hshape, range_tail_four (j - 2)]
  simp [show j - 2 + 1 = j - 1 by omega,
    show j - 2 + 3 = j + 1 by omega, show j - 2 + 4 = j + 2 by omega]

/--
In the interior range, the convolution coefficient `c_k` dominates the four
summands retained in the manuscript: the two terms from `{1,k-1}` and the two
terms from `{2,k-2}`.
-/
theorem c_interior_U_retained_terms_lower {n k : Nat} (hk : 5 <= k) (_hkn : k + 2 <= n) :
    2 * a n 1 * a n (k - 1) + 2 * a n 2 * a n (k - 2) <= c n k := by
  unfold c
  rw [range_interior_six hk]
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    List.map_map, List.map_nil, List.sum_nil]
  have hf1 : fCoeff n 1 = a n 1 := by rw [fCoeff_pos (by omega)]
  have hf2 : fCoeff n 2 = a n 2 := by rw [fCoeff_pos (by omega)]
  have hfkm1 : fCoeff n (k - 1) = a n (k - 1) := by rw [fCoeff_pos (by omega)]
  have hfkm2 : fCoeff n (k - 2) = a n (k - 2) := by rw [fCoeff_pos (by omega)]
  have hk_sub1 : k - 1 = k - 1 := rfl
  have htail1 : k - (k - 2) = 2 := by omega
  have htail2 : k - (k - 1) = 1 := by omega
  simp [fCoeff_zero, hfkm1, hfkm2, htail1, htail2]
  nlinarith

/--
In the interior range, `c_{k-2}` dominates the two endpoint summands retained
in the manuscript's `V`-side estimate.
-/
theorem c_interior_V_retained_terms_lower {n k : Nat} (hk : 5 <= k) (_hkn : k + 2 <= n) :
    2 * a n 1 * a n (k - 3) <= c n (k - 2) := by
  unfold c
  rw [show k - 2 + 1 = k - 1 by omega, range_V_retained hk]
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    List.map_map, List.map_nil, List.sum_nil]
  have hf1 : fCoeff n 1 = a n 1 := by rw [fCoeff_pos (by omega)]
  have hfkm3 : fCoeff n (k - 3) = a n (k - 3) := by rw [fCoeff_pos (by omega)]
  have htail1 : k - 2 - 1 = k - 3 := by omega
  have htail2 : k - 2 - (k - 3) = 1 := by omega
  simp [fCoeff_zero, hfkm3, htail1, htail2]
  nlinarith

/--
Interior truncated-Vandermonde identity in subtraction-free form.  This is the
coefficient version of
`c_j = binom(2n,j+2) - 2 binom(n,j+2) - 2n binom(n,j+1)`.
-/
theorem c_interior_eq_choose_sub_corrections {n j : Nat} (hj : 2 <= j) :
    c n j + 2 * Nat.choose n (j + 2) + 2 * n * Nat.choose n (j + 1) =
      Nat.choose (2 * n) (j + 2) := by
  have hvand := binomialConvolution_eq_choose n (j + 2)
  unfold binomialConvolution coefficientConvolution at hvand
  rw [show j + 2 + 1 = j + 3 by omega, range_vandermonde_interior hj] at hvand
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    List.map_map, List.map_nil, List.sum_nil] at hvand
  have hfullMiddle :
      ((List.range (j - 1)).map
          ((fun i => Nat.choose n i * Nat.choose n (j + 2 - i)) ∘fun i => i + 2)).sum =
        ((List.range (j - 1)).map
          (fun i => Nat.choose n (i + 2) * Nat.choose n (j - i))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have hlt : i < j - 1 := List.mem_range.mp hi
    have hsub : j + 2 - (i + 2) = j - i := by omega
    simp [hsub]
  rw [hfullMiddle] at hvand
  have hc :
      c n j =
        ((List.range (j - 1)).map
          (fun i => Nat.choose n (i + 2) * Nat.choose n (j - i))).sum := by
    unfold c
    rw [range_interior_middle hj]
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
      List.map_map, List.map_nil, List.sum_nil]
    have hmiddle :
        ((List.range (j - 1)).map
            ((fun i => fCoeff n i * fCoeff n (j - i)) ∘fun i => i + 1)).sum =
          ((List.range (j - 1)).map
            (fun i => Nat.choose n (i + 2) * Nat.choose n (j - i))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro i hi
      have hlt : i < j - 1 := List.mem_range.mp hi
      have hleft : fCoeff n (i + 1) = Nat.choose n (i + 2) := by
        rw [fCoeff_pos (by omega)]
        rfl
      have hright : fCoeff n (j - (i + 1)) = Nat.choose n (j - i) := by
        simpa [a, show j - (i + 1) + 1 = j - i by omega] using
          fCoeff_pos (n := n) (k := j - (i + 1)) (by omega)
      change fCoeff n (i + 1) * fCoeff n (j - (i + 1)) =
        Nat.choose n (i + 2) * Nat.choose n (j - i)
      rw [hleft, hright]
    rw [hmiddle]
    simp [fCoeff_zero]
  rw [←hvand]
  rw [hc]
  have hchoose0 : Nat.choose n 0 = 1 := Nat.choose_zero_right n
  have hchoose1 : Nat.choose n 1 = n := Nat.choose_one_right n
  have hsub1 : j + 2 - 0 = j + 2 := by omega
  have hsub2 : j + 2 - 1 = j + 1 := by omega
  have hsub3 : j + 2 - (j + 1) = 1 := by omega
  have hsub4 : j + 2 - (j + 2) = 0 := by omega
  rw [hsub1, hsub2, hsub3, hsub4, hchoose0, hchoose1]
  ring

private theorem c_interior_eq_choose_sub_corrections_rat {n j : Nat} (hj : 2 <= j) :
    (c n j : Rat) =
      (Nat.choose (2 * n) (j + 2) : Rat) -
        2 * (Nat.choose n (j + 2) : Rat) -
        2 * (n : Rat) * (Nat.choose n (j + 1) : Rat) := by
  have h := c_interior_eq_choose_sub_corrections (n := n) (j := j) hj
  have hrat :
      (c n j : Rat) + 2 * (Nat.choose n (j + 2) : Rat) +
          2 * (n : Rat) * (Nat.choose n (j + 1) : Rat) =
        (Nat.choose (2 * n) (j + 2) : Rat) := by
    exact_mod_cast h
  linarith

private theorem interior_a_pred_ratio {n k : Nat} (hk : 1 <= k) (hkn : k + 1 <= n) :
    (a n (k - 1) : Rat) / (a n k : Rat) =
      ((k : Rat) + 1) / ((n : Rat) - (k : Rat)) := by
  have hrecNat := Nat.choose_succ_right_eq n k
  have hrec :
      (a n k : Rat) * ((k + 1 : Nat) : Rat) =
        (a n (k - 1) : Rat) * ((n - k : Nat) : Rat) := by
    have hcast :
        (Nat.choose n (k + 1) : Rat) * ((k + 1 : Nat) : Rat) =
          (Nat.choose n k : Rat) * ((n - k : Nat) : Rat) := by
      exact_mod_cast hrecNat
    unfold a
    rw [show k - 1 + 1 = k by omega]
    exact hcast
  have hden : ((n - k : Nat) : Rat) = (n : Rat) - (k : Rat) := by
    have hInt : ((n - k : Nat) : Int) = (n : Int) - (k : Int) := by omega
    exact_mod_cast hInt
  have hk1 : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by norm_num
  have hapos : (a n k : Rat) ≠ 0 := by
    have hpos : 0 < (a n k : Rat) := by exact_mod_cast a_pos (by omega : k + 1 <= n)
    positivity
  have hgap : (n : Rat) - (k : Rat) ≠ 0 := by
    have hpos : 0 < (n : Rat) - (k : Rat) := by
      have hlt : (k : Rat) < (n : Rat) := by exact_mod_cast (show k < n by omega)
      linarith
    positivity
  rw [hden, hk1] at hrec
  field_simp [hapos, hgap]
  nlinarith

private theorem interior_a_succ_ratio {n k : Nat} (hkn : k + 2 <= n) :
    (a n (k + 1) : Rat) =
      (a n k : Rat) * (((n : Rat) - (k : Rat) - 1) / ((k : Rat) + 2)) := by
  have hratio := interior_a_pred_ratio (n := n) (k := k + 1) (by omega) hkn
  have hapos : (a n k : Rat) ≠ 0 := by
    have hpos : 0 < (a n k : Rat) := by exact_mod_cast a_pos (by omega : k + 1 <= n)
    positivity
  have hapos1 : (a n (k + 1) : Rat) ≠ 0 := by
    have hpos : 0 < (a n (k + 1) : Rat) := by
      exact_mod_cast a_pos (by omega : k + 2 <= n)
    positivity
  have hgap : (n : Rat) - (k : Rat) - 1 ≠ 0 := by
    have hpos : 0 < (n : Rat) - (k : Rat) - 1 := by
      have hlt : (k + 1 : Rat) < (n : Rat) := by
        exact_mod_cast (show k + 1 < n by omega)
      linarith
    positivity
  have hk2 : (k : Rat) + 2 ≠ 0 := by positivity
  have hden :
      (n : Rat) - ((k + 1 : Nat) : Rat) = (n : Rat) - (k : Rat) - 1 := by
    norm_num
    ring
  rw [show k + 1 - 1 = k by omega] at hratio
  rw [hden] at hratio
  field_simp [hapos, hapos1, hgap, hk2] at hratio ⊢
  nlinarith

private theorem choose_two_mul_succ_ratio {n k : Nat} (h : k + 3 <= 2 * n) :
    (Nat.choose (2 * n) (k + 3) : Rat) =
      (Nat.choose (2 * n) (k + 2) : Rat) *
        ((2 * (n : Rat) - (k : Rat) - 2) / ((k : Rat) + 3)) := by
  have hrecNat := Nat.choose_succ_right_eq (2 * n) (k + 2)
  have hrec :
      (Nat.choose (2 * n) (k + 3) : Rat) * ((k + 3 : Nat) : Rat) =
        (Nat.choose (2 * n) (k + 2) : Rat) * ((2 * n - (k + 2) : Nat) : Rat) := by
    exact_mod_cast hrecNat
  have hk3 : ((k + 3 : Nat) : Rat) = (k : Rat) + 3 := by norm_num
  have hsub : ((2 * n - (k + 2) : Nat) : Rat) = 2 * (n : Rat) - (k : Rat) - 2 := by
    have hInt : ((2 * n - (k + 2) : Nat) : Int) =
        2 * (n : Int) - (k : Int) - 2 := by omega
    exact_mod_cast hInt
  have hk3nz : (k : Rat) + 3 ≠ 0 := by positivity
  rw [hk3, hsub] at hrec
  field_simp [hk3nz]
  linarith

private theorem choose_row_next_ratio {n k : Nat} (hkn : k + 2 <= n) :
    (Nat.choose n (k + 3) : Rat) =
      (a n (k + 1) : Rat) * (((n : Rat) - (k : Rat) - 2) / ((k : Rat) + 3)) := by
  have hrecNat := Nat.choose_succ_right_eq n (k + 2)
  have hrec :
      (Nat.choose n (k + 3) : Rat) * ((k + 3 : Nat) : Rat) =
        (Nat.choose n (k + 2) : Rat) * ((n - (k + 2) : Nat) : Rat) := by
    exact_mod_cast hrecNat
  have hk3 : ((k + 3 : Nat) : Rat) = (k : Rat) + 3 := by norm_num
  have hsub : ((n - (k + 2) : Nat) : Rat) = (n : Rat) - (k : Rat) - 2 := by
    have hInt : ((n - (k + 2) : Nat) : Int) = (n : Int) - (k : Int) - 2 := by omega
    exact_mod_cast hInt
  have hk3nz : (k : Rat) + 3 ≠ 0 := by positivity
  rw [hk3, hsub, show (Nat.choose n (k + 2) : Rat) = (a n (k + 1) : Rat) by rfl] at hrec
  field_simp [hk3nz]
  linarith

private theorem interior_a_pred_pred_ratio {n k : Nat} (hk : 2 <= k) (hkn : k + 2 <= n) :
    (a n (k - 2) : Rat) / (a n k : Rat) =
      (k : Rat) * ((k : Rat) + 1) /
        ((((n : Rat) - (k : Rat)) + 1) * ((n : Rat) - (k : Rat))) := by
  have hrec1 := interior_a_pred_ratio (n := n) (k := k) (by omega) (by omega)
  have hrec2 := interior_a_pred_ratio (n := n) (k := k - 1) (by omega) (by omega)
  have hapos1 : (a n (k - 1) : Rat) ≠ 0 := by
    have hpos : 0 < (a n (k - 1) : Rat) := by
      exact_mod_cast a_pos (by omega : k - 1 + 1 <= n)
    positivity
  have hapos : (a n k : Rat) ≠ 0 := by
    have hpos : 0 < (a n k : Rat) := by exact_mod_cast a_pos (by omega : k + 1 <= n)
    positivity
  have hgap : (n : Rat) - (k : Rat) ≠ 0 := by
    have hpos : 0 < (n : Rat) - (k : Rat) := by
      have hlt : (k : Rat) < (n : Rat) := by exact_mod_cast (show k < n by omega)
      linarith
    positivity
  have hgap1 : ((n : Rat) - (k : Rat)) + 1 ≠ 0 := by
    have hpos : 0 < ((n : Rat) - (k : Rat)) + 1 := by
      have hlt : (k : Rat) < (n : Rat) := by exact_mod_cast (show k < n by omega)
      linarith
    positivity
  have hrec2' :
      (a n (k - 2) : Rat) / (a n (k - 1) : Rat) =
        (k : Rat) / (((n : Rat) - (k : Rat)) + 1) := by
    have hkminus : ((k - 1 : Nat) : Rat) + 1 = (k : Rat) := by
      have hInt : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
      exact_mod_cast (by omega : (k - 1 : Nat) + 1 = k)
    have hnminus :
        (n : Rat) - ((k - 1 : Nat) : Rat) = ((n : Rat) - (k : Rat)) + 1 := by
      have hcast : ((k - 1 : Nat) : Rat) = (k : Rat) - 1 := by
        have hInt : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
        exact_mod_cast hInt
      rw [hcast]
      ring
    rw [show k - 1 - 1 = k - 2 by omega] at hrec2
    simpa [hkminus, hnminus] using hrec2
  calc
    (a n (k - 2) : Rat) / (a n k : Rat) =
        ((a n (k - 2) : Rat) / (a n (k - 1) : Rat)) *
          ((a n (k - 1) : Rat) / (a n k : Rat)) := by
      field_simp [hapos1, hapos]
    _ = ((k : Rat) / (((n : Rat) - (k : Rat)) + 1)) *
          (((k : Rat) + 1) / ((n : Rat) - (k : Rat))) := by
      rw [hrec2', hrec1]
    _ = (k : Rat) * ((k : Rat) + 1) /
        ((((n : Rat) - (k : Rat)) + 1) * ((n : Rat) - (k : Rat))) := by
      field_simp [hgap, hgap1]

private theorem interior_a_one_rat {n : Nat} (hn : 1 <= n) :
    (a n 1 : Rat) = (n : Rat) * ((n : Rat) - 1) / 2 := by
  have h := two_mul_a_one n
  have hrat : (2 : Rat) * (a n 1 : Rat) = (n : Rat) * ((n - 1 : Nat) : Rat) := by
    have hcast : (2 : Rat) * (a n 1 : Rat) = (a n 0 : Rat) * ((n - 1 : Nat) : Rat) := by
      exact_mod_cast h
    simpa [a_zero_right] using hcast
  have hnminus : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
    have hInt : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
    exact_mod_cast hInt
  rw [hnminus] at hrat
  linarith

private theorem interior_a_two_rat {n : Nat} (hn : 2 <= n) :
    (a n 2 : Rat) = (n : Rat) * ((n : Rat) - 1) * ((n : Rat) - 2) / 6 := by
  have h2 := three_mul_a_two n
  have ha1 := interior_a_one_rat (n := n) (by omega)
  have hrat : (3 : Rat) * (a n 2 : Rat) = (a n 1 : Rat) * ((n - 2 : Nat) : Rat) := by
    exact_mod_cast h2
  have hnminus : ((n - 2 : Nat) : Rat) = (n : Rat) - 2 := by
    have hInt : ((n - 2 : Nat) : Int) = (n : Int) - 2 := by omega
    exact_mod_cast hInt
  rw [ha1, hnminus] at hrat
  linarith

/-- Rat form of the retained-summand lower bound for `q_k = c_k/a_k`. -/
theorem interior_U_q_lower_bound_rat {n k : Nat} (hk : 5 <= k) (hkn : k + 2 <= n) :
    (n : Rat) * ((n : Rat) - 1) * ((k : Rat) + 1) / ((n : Rat) - (k : Rat)) +
        (n : Rat) * ((n : Rat) - 1) * ((n : Rat) - 2) *
          (k : Rat) * ((k : Rat) + 1) /
            (3 * (((n : Rat) - (k : Rat)) + 1) * ((n : Rat) - (k : Rat))) <=
      (c n k : Rat) / (a n k : Rat) := by
  have hretNat := c_interior_U_retained_terms_lower (n := n) (k := k) hk hkn
  have hret :
      2 * (a n 1 : Rat) * (a n (k - 1) : Rat) +
          2 * (a n 2 : Rat) * (a n (k - 2) : Rat) <=
        (c n k : Rat) := by
    exact_mod_cast hretNat
  have hapos_pos : 0 < (a n k : Rat) := by
    exact_mod_cast a_pos (by omega : k + 1 <= n)
  have hdiv := div_le_div_of_nonneg_right hret (le_of_lt hapos_pos)
  have hpred := interior_a_pred_ratio (n := n) (k := k) (by omega) (by omega)
  have hpredpred := interior_a_pred_pred_ratio (n := n) (k := k) (by omega) hkn
  have ha1 := interior_a_one_rat (n := n) (by omega)
  have ha2 := interior_a_two_rat (n := n) (by omega)
  have hrewrite :
      (2 * (a n 1 : Rat) * (a n (k - 1) : Rat) +
          2 * (a n 2 : Rat) * (a n (k - 2) : Rat)) / (a n k : Rat) =
        (n : Rat) * ((n : Rat) - 1) * ((k : Rat) + 1) / ((n : Rat) - (k : Rat)) +
          (n : Rat) * ((n : Rat) - 1) * ((n : Rat) - 2) *
            (k : Rat) * ((k : Rat) + 1) /
              (3 * (((n : Rat) - (k : Rat)) + 1) * ((n : Rat) - (k : Rat))) := by
    have hapos : (a n k : Rat) ≠ 0 := ne_of_gt hapos_pos
    have hgap : (n : Rat) - (k : Rat) ≠ 0 := by
      have hpos : 0 < (n : Rat) - (k : Rat) := by
        have hlt : (k : Rat) < (n : Rat) := by exact_mod_cast (show k < n by omega)
        linarith
      positivity
    have hgap1 : ((n : Rat) - (k : Rat)) + 1 ≠ 0 := by
      have hpos : 0 < ((n : Rat) - (k : Rat)) + 1 := by
        have hlt : (k : Rat) < (n : Rat) := by exact_mod_cast (show k < n by omega)
        linarith
      positivity
    calc
      (2 * (a n 1 : Rat) * (a n (k - 1) : Rat) +
          2 * (a n 2 : Rat) * (a n (k - 2) : Rat)) / (a n k : Rat)
          = 2 * (a n 1 : Rat) * ((a n (k - 1) : Rat) / (a n k : Rat)) +
              2 * (a n 2 : Rat) * ((a n (k - 2) : Rat) / (a n k : Rat)) := by
        field_simp [hapos]
      _ =
        (n : Rat) * ((n : Rat) - 1) * ((k : Rat) + 1) / ((n : Rat) - (k : Rat)) +
          (n : Rat) * ((n : Rat) - 1) * ((n : Rat) - 2) *
            (k : Rat) * ((k : Rat) + 1) /
              (3 * (((n : Rat) - (k : Rat)) + 1) * ((n : Rat) - (k : Rat))) := by
        rw [hpred, hpredpred, ha1, ha2]
        field_simp [hgap, hgap1]
        ring
  rw [←hrewrite]
  exact hdiv

/-- Rat form of the retained endpoint lower bound for `q_{k-2}` on the `V` side. -/
theorem interior_V_q_lower_bound_rat {n k : Nat} (hk : 5 <= k) (hkn : k + 2 <= n) :
    (n : Rat) * ((n : Rat) - 1) * ((k : Rat) - 1) / (((n : Rat) - (k : Rat)) + 2) <=
      (c n (k - 2) : Rat) / (a n (k - 2) : Rat) := by
  have hretNat := c_interior_V_retained_terms_lower (n := n) (k := k) hk hkn
  have hret :
      2 * (a n 1 : Rat) * (a n (k - 3) : Rat) <= (c n (k - 2) : Rat) := by
    exact_mod_cast hretNat
  have hapos_pos : 0 < (a n (k - 2) : Rat) := by
    exact_mod_cast a_pos (by omega : k - 2 + 1 <= n)
  have hdiv := div_le_div_of_nonneg_right hret (le_of_lt hapos_pos)
  have hpred := interior_a_pred_ratio (n := n) (k := k - 2) (by omega) (by omega)
  have ha1 := interior_a_one_rat (n := n) (by omega)
  have hrewrite :
      (2 * (a n 1 : Rat) * (a n (k - 3) : Rat)) / (a n (k - 2) : Rat) =
        (n : Rat) * ((n : Rat) - 1) * ((k : Rat) - 1) /
          (((n : Rat) - (k : Rat)) + 2) := by
    have hapos : (a n (k - 2) : Rat) ≠ 0 := ne_of_gt hapos_pos
    have hden : (n : Rat) - ((k - 2 : Nat) : Rat) = ((n : Rat) - (k : Rat)) + 2 := by
      have hcast : ((k - 2 : Nat) : Rat) = (k : Rat) - 2 := by
        have hInt : ((k - 2 : Nat) : Int) = (k : Int) - 2 := by omega
        exact_mod_cast hInt
      rw [hcast]
      ring
    have hkminus : ((k - 2 : Nat) : Rat) + 1 = (k : Rat) - 1 := by
      have hcast : ((k - 2 : Nat) : Rat) = (k : Rat) - 2 := by
        have hInt : ((k - 2 : Nat) : Int) = (k : Int) - 2 := by omega
        exact_mod_cast hInt
      rw [hcast]
      ring
    rw [show k - 2 - 1 = k - 3 by omega] at hpred
    rw [hden, hkminus] at hpred
    calc
      (2 * (a n 1 : Rat) * (a n (k - 3) : Rat)) / (a n (k - 2) : Rat)
          = 2 * (a n 1 : Rat) * ((a n (k - 3) : Rat) / (a n (k - 2) : Rat)) := by
        field_simp [hapos]
      _ = (n : Rat) * ((n : Rat) - 1) * ((k : Rat) - 1) /
          (((n : Rat) - (k : Rat)) + 2) := by
        rw [hpred, ha1]
        field_simp
  rw [←hrewrite]
  exact hdiv

/--
The manuscript's positive polynomial `P(k,s)` proves that the retained
four-summand lower bound for `q_k` is at least the threshold needed for the
`U`-side reference-ratio estimate in the interior window.
-/
theorem interior_U_lower_bound_ge_threshold_rat {n k : Nat}
    (hk : 5 <= k) (hkn : k + 2 <= n) :
    (n : Rat) * ((n : Rat) - 1) * ((k : Rat) + 1) / ((n : Rat) - (k : Rat)) +
        (n : Rat) * ((n : Rat) - 1) * ((n : Rat) - 2) *
          (k : Rat) * ((k : Rat) + 1) /
            (3 * (((n : Rat) - (k : Rat)) + 1) * ((n : Rat) - (k : Rat))) >=
      (n : Rat) * (((2 * (k : Rat) + 4) * (n : Rat)) - (5 * (k : Rat) + 13)) /
        (2 * (n : Rat) + 1) := by
  let s : Nat := n - k - 2
  have hs : (n : Rat) = (k : Rat) + (s : Rat) + 2 := by
    have hsNat : k + s + 2 = n := by
      dsimp [s]
      omega
    exact_mod_cast hsNat.symm
  have hden1 : (n : Rat) - (k : Rat) ≠ 0 := by
    have hpos : (0 : Rat) < (n : Rat) - (k : Rat) := by
      have hlt : (k : Rat) < (n : Rat) := by exact_mod_cast (show k < n by omega)
      linarith
    positivity
  have hden2 : ((n : Rat) - (k : Rat)) + 1 ≠ 0 := by
    have hpos : (0 : Rat) < ((n : Rat) - (k : Rat)) + 1 := by
      have hbase : (0 : Rat) < (n : Rat) - (k : Rat) := by
        have hlt : (k : Rat) < (n : Rat) := by exact_mod_cast (show k < n by omega)
        linarith
      linarith
    positivity
  have hden3 : 2 * (n : Rat) + 1 ≠ 0 := by positivity
  have hgap :
      (n : Rat) * ((n : Rat) - 1) * ((k : Rat) + 1) / ((n : Rat) - (k : Rat)) +
          (n : Rat) * ((n : Rat) - 1) * ((n : Rat) - 2) *
            (k : Rat) * ((k : Rat) + 1) /
              (3 * (((n : Rat) - (k : Rat)) + 1) * ((n : Rat) - (k : Rat))) -
        (n : Rat) * (((2 * (k : Rat) + 4) * (n : Rat)) - (5 * (k : Rat) + 13)) /
          (2 * (n : Rat) + 1) =
        (n : Rat) * (interiorUPoly k s : Rat) /
          (3 * ((n : Rat) - (k : Rat)) * (((n : Rat) - (k : Rat)) + 1) *
          (2 * (n : Rat) + 1)) := by
    rw [hs]
    have hs2 : (2 + (s : Rat)) ≠ 0 := by positivity
    have hs3 : (3 + (s : Rat)) ≠ 0 := by positivity
    have hks : 2 * ((k : Rat) + (s : Rat) + 2) + 1 ≠ 0 := by positivity
    have hs23 : 6 + (s : Rat) * 5 + (s : Rat) ^ 2 ≠ 0 := by positivity
    have hs23three : 18 + (s : Rat) * 15 + (s : Rat) ^ 2 * 3 ≠ 0 := by positivity
    have hkss : 5 + (k : Rat) * 2 + (s : Rat) * 2 ≠ 0 := by positivity
    have hcommon :
        90 + (k : Rat) * 36 + (k : Rat) * (s : Rat) * 30 +
            (k : Rat) * (s : Rat) ^ 2 * 6 + (s : Rat) * 111 +
            (s : Rat) ^ 2 * 45 + (s : Rat) ^ 3 * 6 ≠ 0 := by
      positivity
    have hcoef1 : 6 <= 2 * k ^ 2 + 2 * k := by
      nlinarith [sq_nonneg (k : Rat), (show (5 : Rat) <= k by exact_mod_cast hk)]
    have hcoef2 : 6 <= 6 * k ^ 3 + 19 * k ^ 2 + 19 * k := by
      nlinarith [sq_nonneg (k : Rat), (show (5 : Rat) <= k by exact_mod_cast hk)]
    unfold interiorUPoly
    norm_num [Nat.cast_sub hcoef1, Nat.cast_sub hcoef2]
    ring_nf
    field_simp [hs2, hs3, hks, hs23, hs23three, hkss, hcommon]
    ring
  have hpoly : 0 < (interiorUPoly k s : Rat) := by
    exact_mod_cast interiorUPoly_positive k s
  have hnum : 0 <= (n : Rat) * (interiorUPoly k s : Rat) := by
    positivity
  have hdenpos :
      0 <
        3 * ((n : Rat) - (k : Rat)) * (((n : Rat) - (k : Rat)) + 1) *
          (2 * (n : Rat) + 1) := by
    have hnk : 0 < (n : Rat) - (k : Rat) := by
      have hlt : (k : Rat) < (n : Rat) := by exact_mod_cast (show k < n by omega)
      linarith
    positivity
  have hnonneg :
      0 <=
        (n : Rat) * (interiorUPoly k s : Rat) /
          (3 * ((n : Rat) - (k : Rat)) * (((n : Rat) - (k : Rat)) + 1) *
            (2 * (n : Rat) + 1)) := by
    positivity
  linarith

/--
Combined interior `U`-side estimate for the quotient `q_k = c_k/a_k`.
This is the Lean-facing bridge from the retained convolution summands to the
manuscript's reference-ratio threshold.
-/
theorem interior_U_q_ge_threshold_rat {n k : Nat}
    (hk : 5 <= k) (hkn : k + 2 <= n) :
    (n : Rat) * (((2 * (k : Rat) + 4) * (n : Rat)) - (5 * (k : Rat) + 13)) /
        (2 * (n : Rat) + 1) <=
      (c n k : Rat) / (a n k : Rat) := by
  have hthreshold :=
    interior_U_lower_bound_ge_threshold_rat (n := n) (k := k) hk hkn
  have hq := interior_U_q_lower_bound_rat (n := n) (k := k) hk hkn
  exact le_trans hthreshold hq

/--
The manuscript recurrence for `q_j = c_j/a_j` in the interior window,
specialized to the step from `k` to `k+1`.
-/
theorem interior_q_succ_recurrence_rat {n k : Nat} (hk : 5 <= k) (hkn : k + 2 <= n) :
    (c n (k + 1) : Rat) / (a n (k + 1) : Rat) =
      (((2 * (n : Rat) - (k : Rat) - 2) * ((k : Rat) + 2)) /
          (((k : Rat) + 3) * ((n : Rat) - (k : Rat) - 1))) *
        ((c n k : Rat) / (a n k : Rat)) +
      (2 * (n : Rat) * ((n : Rat) - 1) * ((k : Rat) + 2)) /
        (((k : Rat) + 3) * ((n : Rat) - (k : Rat) - 1)) := by
  have hck := c_interior_eq_choose_sub_corrections_rat (n := n) (j := k) (by omega)
  have hck1 := c_interior_eq_choose_sub_corrections_rat (n := n) (j := k + 1) (by omega)
  have ha := interior_a_succ_ratio (n := n) (k := k) hkn
  have hB := choose_two_mul_succ_ratio (n := n) (k := k) (by omega)
  have hnext := choose_row_next_ratio (n := n) (k := k) hkn
  have hapos : (a n k : Rat) ≠ 0 := by
    have hpos : 0 < (a n k : Rat) := by exact_mod_cast a_pos (by omega : k + 1 <= n)
    positivity
  have hapos1 : (a n (k + 1) : Rat) ≠ 0 := by
    have hpos : 0 < (a n (k + 1) : Rat) := by
      exact_mod_cast a_pos (by omega : k + 2 <= n)
    positivity
  have hgap : (n : Rat) - (k : Rat) - 1 ≠ 0 := by
    have hpos : 0 < (n : Rat) - (k : Rat) - 1 := by
      have hlt : (k + 1 : Rat) < (n : Rat) := by
        exact_mod_cast (show k + 1 < n by omega)
      linarith
    positivity
  have hk2 : (k : Rat) + 2 ≠ 0 := by positivity
  have hk3 : (k : Rat) + 3 ≠ 0 := by positivity
  rw [hck1, hck, hB, hnext]
  rw [show (Nat.choose n (k + 2) : Rat) = (a n (k + 1) : Rat) by rfl,
    show (Nat.choose n (k + 1) : Rat) = (a n k : Rat) by rfl]
  rw [ha]
  field_simp [hapos, hapos1, hgap, hk2, hk3]
  ring

/--
Algebraic bridge for the manuscript display following the recurrence for
`q_{k+1}`.  Once the displayed recurrence is supplied, the already verified
threshold bound for `q_k` gives the cross-multiplied `U` reference bound.
-/
theorem interior_U_reference_bound_rat_of_q_succ_recurrence {n k : Nat}
    (hk : 5 <= k) (hkn : k + 2 <= n)
    (hqrec :
      (c n (k + 1) : Rat) / (a n (k + 1) : Rat) =
        (((2 * (n : Rat) - (k : Rat) - 2) * ((k : Rat) + 2)) /
            (((k : Rat) + 3) * ((n : Rat) - (k : Rat) - 1))) *
          ((c n k : Rat) / (a n k : Rat)) +
        (2 * (n : Rat) * ((n : Rat) - 1) * ((k : Rat) + 2)) /
          (((k : Rat) + 3) * ((n : Rat) - (k : Rat) - 1))) :
    (referenceDenominator k : Rat) * (U n (k + 1) : Rat) <=
      (referenceNumerator n k : Rat) * (U n k : Rat) := by
  unfold referenceDenominator referenceNumerator
  have hq := interior_U_q_ge_threshold_rat (n := n) (k := k) hk hkn
  have hfk : fCoeff n k = a n k := fCoeff_pos (by omega)
  have hfk1 : fCoeff n (k + 1) = a n (k + 1) := fCoeff_pos (by omega)
  have hapos_pos : 0 < (a n k : Rat) := by
    exact_mod_cast a_pos (by omega : k + 1 <= n)
  have hapos : (a n k : Rat) ≠ 0 := by
    have hpos : 0 < (a n k : Rat) := hapos_pos
    positivity
  have hapos1 : (a n (k + 1) : Rat) ≠ 0 := by
    have hpos : 0 < (a n (k + 1) : Rat) := by
      exact_mod_cast a_pos (by omega : k + 2 <= n)
    positivity
  have hgap : (n : Rat) - (k : Rat) - 1 ≠ 0 := by
    have hpos : 0 < (n : Rat) - (k : Rat) - 1 := by
      have hlt : (k + 1 : Rat) < (n : Rat) := by
        exact_mod_cast (show k + 1 < n by omega)
      linarith
    positivity
  have hk2 : (k : Rat) + 2 ≠ 0 := by positivity
  have hk3 : (k : Rat) + 3 ≠ 0 := by positivity
  have hn2 : 2 * (n : Rat) + 1 ≠ 0 := by positivity
  have hanext :
      (a n (k + 1) : Rat) =
        (a n k : Rat) * (((n : Rat) - (k : Rat) - 1) / ((k : Rat) + 2)) := by
    have hratio := interior_a_pred_ratio (n := n) (k := k + 1) (by omega) hkn
    have hden :
        (n : Rat) - ((k + 1 : Nat) : Rat) = (n : Rat) - (k : Rat) - 1 := by
      norm_num
      ring
    rw [show k + 1 - 1 = k by omega] at hratio
    rw [hden] at hratio
    field_simp [hapos, hapos1, hgap, hk2] at hratio ⊢
    nlinarith
  have hUk :
      (U n k : Rat) =
        (a n k : Rat) * (((c n k : Rat) / (a n k : Rat)) + 3) := by
    unfold U
    rw [hfk]
    push_cast
    field_simp [hapos]
  have hUk1 :
      (U n (k + 1) : Rat) =
        (a n (k + 1) : Rat) *
          (((c n (k + 1) : Rat) / (a n (k + 1) : Rat)) + 3) := by
    unfold U
    rw [hfk1]
    push_cast
    field_simp [hapos1]
  have hnumcast : ((2 * n - k - 1 : Nat) : Rat) = 2 * (n : Rat) - (k : Rat) - 1 := by
    have hInt : ((2 * n - k - 1 : Nat) : Int) = 2 * (n : Int) - (k : Int) - 1 := by
      omega
    exact_mod_cast hInt
  rw [hUk, hUk1, hqrec, hanext]
  rw [hnumcast]
  field_simp [hapos, hgap, hk2, hk3, hn2] at hq ⊢
  norm_num at hq ⊢
  ring_nf at hq ⊢
  nlinarith [hapos_pos]

/-- The `U`-side binomial reference bound throughout the interior window. -/
theorem interior_U_reference_bound_rat {n k : Nat} (hk : 5 <= k) (hkn : k + 2 <= n) :
    (referenceDenominator k : Rat) * (U n (k + 1) : Rat) <=
      (referenceNumerator n k : Rat) * (U n k : Rat) := by
  exact interior_U_reference_bound_rat_of_q_succ_recurrence (n := n) (k := k) hk hkn
    (interior_q_succ_recurrence_rat (n := n) (k := k) hk hkn)

/-- Nat form of the `U`-side binomial reference bound in the interior window. -/
theorem interior_U_reference_bound {n k : Nat} (hk : 5 <= k) (hkn : k + 2 <= n) :
    referenceDenominator k * U n (k + 1) <=
      referenceNumerator n k * U n k := by
  have h := interior_U_reference_bound_rat (n := n) (k := k) hk hkn
  exact_mod_cast h

/-! ## U-side interior lower reference bound -/

/-- Closed form for `U n k` in the interior range `2 <= k`. -/
private theorem interior_U_closed_form_rat {n k : Nat} (hk : 2 <= k) (_hkn : k + 2 <= n) :
    (U n k : Rat) =
      (Nat.choose (2 * n) (k + 2) : Rat) -
        2 * (Nat.choose n (k + 2) : Rat) +
        ((3 : Rat) - 2 * (n : Rat)) * (Nat.choose n (k + 1) : Rat) := by
  have hc := c_interior_eq_choose_sub_corrections_rat (n := n) (j := k) (by omega)
  have hc_simp : (c n k : Rat) = (Nat.choose (2 * n) (k + 2) : Rat) -
      2 * (Nat.choose n (k + 2) : Rat) -
      2 * (n : Rat) * (Nat.choose n (k + 1) : Rat) := by
    simpa using hc
  have hfk_val : (fCoeff n k : Rat) = (Nat.choose n (k + 1) : Rat) := by
    rw [fCoeff_eq_a_of_one_le (by omega), a]
  unfold U
  push_cast
  rw [hc_simp, hfk_val]
  ring

/-- Closed form for `U n (k-1)` in the interior range `3 <= k`. -/
private theorem interior_U_pred_closed_form_rat {n k : Nat} (hk : 3 <= k) (_hkn : k + 2 <= n) :
    (U n (k - 1) : Rat) =
      (Nat.choose (2 * n) (k + 1) : Rat) -
        2 * (Nat.choose n (k + 1) : Rat) +
        ((3 : Rat) - 2 * (n : Rat)) * (Nat.choose n k : Rat) := by
  have hc := c_interior_eq_choose_sub_corrections_rat (n := n) (j := k - 1) (by omega : 2 <= k - 1)
  have hc_simp : (c n (k - 1) : Rat) = (Nat.choose (2 * n) (k + 1) : Rat) -
      2 * (Nat.choose n (k + 1) : Rat) -
      2 * (n : Rat) * (Nat.choose n k : Rat) := by
    simpa [show (k - 1 : Nat) + 1 = k by omega,
      show (k - 1 : Nat) + 2 = k + 1 by omega] using hc
  have hfk_val : (fCoeff n (k - 1) : Rat) = (Nat.choose n k : Rat) := by
    have hpos : 1 <= k - 1 := by omega
    rw [fCoeff_eq_a_of_one_le hpos, a]
    rw [show k - 1 + 1 = k by omega]
  unfold U
  push_cast
  rw [hc_simp, hfk_val]
  ring

/--
The lower reference-ratio estimate on the `U` side in the window
`4 <= k` with `k+2 <= n`.  This is the dual of `interior_U_reference_bound`.

The proof uses the Vandermonde closed forms and binomial recurrences to reduce
the inequality to
`(n k (2 n - 5) + 2 n (n - 1) + 3) * binom(n,k) / (k+1) >= 0`,
which holds throughout the large-parameter interior window (and at `k = 4`).
-/
theorem interior_U_lower_reference_bound_rat {n k : Nat}
    (hk : 4 <= k) (hkn : k + 2 <= n) :
    (referenceNumerator n k : Rat) * (U n (k - 1) : Rat) <=
      (referenceDenominator k : Rat) * (U n k : Rat) := by
  unfold referenceDenominator referenceNumerator
  have hnumcast : ((2 * n - k - 1 : Nat) : Rat) = 2 * (n : Rat) - (k : Rat) - 1 := by
    have hInt : ((2 * n - k - 1 : Nat) : Int) = 2 * (n : Int) - (k : Int) - 1 := by omega
    exact_mod_cast hInt
  rw [hnumcast]
  have hUk := interior_U_closed_form_rat (n := n) (k := k) (by omega) hkn
  have hUkpred := interior_U_pred_closed_form_rat (n := n) (k := k) (by omega) hkn
  rw [hUk, hUkpred]
  push_cast
  -- Goal: (2n-k-1)*(A - 2*B + (3-2n)*C) <= (k+2)*(A1 - 2*B1 + (3-2n)*B)
  let A : Rat := (Nat.choose (2 * n) (k + 1) : Rat)
  let B : Rat := (Nat.choose n (k + 1) : Rat)
  let C : Rat := (Nat.choose n k : Rat)
  let A1 : Rat := (Nat.choose (2 * n) (k + 2) : Rat)
  let B1 : Rat := (Nat.choose n (k + 2) : Rat)
  have hrecA : ((k : Rat) + 2) * A1 = (2 * (n : Rat) - (k : Rat) - 1) * A := by
    have hrecNat := Nat.choose_succ_right_eq (2 * n) (k + 1)
    have hrec : (A1 : Rat) * ((k + 2 : Nat) : Rat) =
        (A : Rat) * ((2 * n - (k + 1) : Nat) : Rat) := by
      unfold A1 A; exact_mod_cast hrecNat
    have hk2 : ((k + 2 : Nat) : Rat) = (k : Rat) + 2 := by norm_num
    have hsub : ((2 * n - (k + 1) : Nat) : Rat) = 2 * (n : Rat) - (k : Rat) - 1 := by
      have hInt : ((2 * n - (k + 1) : Nat) : Int) = 2 * (n : Int) - (k : Int) - 1 := by omega
      exact_mod_cast hInt
    rw [hk2, hsub] at hrec
    linarith
  have hrecB : ((k : Rat) + 2) * B1 = ((n : Rat) - (k : Rat) - 1) * B := by
    have hrecNat := Nat.choose_succ_right_eq n (k + 1)
    have hrec : (B1 : Rat) * ((k + 2 : Nat) : Rat) =
        (B : Rat) * ((n - (k + 1) : Nat) : Rat) := by
      unfold B1 B; exact_mod_cast hrecNat
    have hk2 : ((k + 2 : Nat) : Rat) = (k : Rat) + 2 := by norm_num
    have hsub : ((n - (k + 1) : Nat) : Rat) = (n : Rat) - (k : Rat) - 1 := by
      have hInt : ((n - (k + 1) : Nat) : Int) = (n : Int) - (k : Int) - 1 := by omega
      exact_mod_cast hInt
    rw [hk2, hsub] at hrec
    linarith
  have hrecC : ((k : Rat) + 1) * B = ((n : Rat) - (k : Rat)) * C := by
    have hrecNat := Nat.choose_succ_right_eq n k
    have hrec : (B : Rat) * ((k + 1 : Nat) : Rat) =
        (C : Rat) * ((n - k : Nat) : Rat) := by
      unfold B C; exact_mod_cast hrecNat
    have hk1 : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by norm_num
    have hsub : ((n - k : Nat) : Rat) = (n : Rat) - (k : Rat) := by
      have hInt : ((n - k : Nat) : Int) = (n : Int) - (k : Int) := by omega
      exact_mod_cast hInt
    rw [hk1, hsub] at hrec
    linarith
  -- Key identity:
  -- (k+2)*U_k - (2n-k-1)*U_{k-1}
  --   = [2n(n-k) + (3-2n)(1-n k)] / (k+1) * C
  --   = [n k (2n-5) + 2n(n-1) + 3] / (k+1) * C
  have hkey :
      ((k : Rat) + 2) *
          (A1 - 2 * B1 + ((3 : Rat) - 2 * (n : Rat)) * B) -
        (2 * (n : Rat) - (k : Rat) - 1) *
          (A - 2 * B + ((3 : Rat) - 2 * (n : Rat)) * C) =
        (((n : Rat) * (k : Rat) * (2 * (n : Rat) - 5) +
            2 * (n : Rat) * ((n : Rat) - 1) + 3) * C) /
          ((k : Rat) + 1) := by
    have hk1pos : ((k : Rat) + 1) ≠ 0 := by positivity
    have hA : ((k : Rat) + 2) * A1 - (2 * (n : Rat) - (k : Rat) - 1) * A = 0 := by
      linarith
    -- First reduce using the A-recurrence, then clear the remaining binomial steps.
    have hraw :
        ((k : Rat) + 2) *
            (A1 - 2 * B1 + ((3 : Rat) - 2 * (n : Rat)) * B) -
          (2 * (n : Rat) - (k : Rat) - 1) *
            (A - 2 * B + ((3 : Rat) - 2 * (n : Rat)) * C) =
          2 * (n : Rat) * B +
            ((3 : Rat) - 2 * (n : Rat)) *
              (((k : Rat) + 2) * B - (2 * (n : Rat) - (k : Rat) - 1) * C) := by
      calc
        ((k : Rat) + 2) *
              (A1 - 2 * B1 + ((3 : Rat) - 2 * (n : Rat)) * B) -
            (2 * (n : Rat) - (k : Rat) - 1) *
              (A - 2 * B + ((3 : Rat) - 2 * (n : Rat)) * C) =
          (((k : Rat) + 2) * A1 - (2 * (n : Rat) - (k : Rat) - 1) * A) +
            (-2 * ((k : Rat) + 2) * B1 + 2 * (2 * (n : Rat) - (k : Rat) - 1) * B) +
            ((3 : Rat) - 2 * (n : Rat)) *
              (((k : Rat) + 2) * B - (2 * (n : Rat) - (k : Rat) - 1) * C) := by
          ring
        _ =
          0 +
            (-2 * (((n : Rat) - (k : Rat) - 1) * B) +
              2 * (2 * (n : Rat) - (k : Rat) - 1) * B) +
            ((3 : Rat) - 2 * (n : Rat)) *
              (((k : Rat) + 2) * B - (2 * (n : Rat) - (k : Rat) - 1) * C) := by
          rw [hA]
          have hBsubst :
              -2 * ((k : Rat) + 2) * B1 =
                -2 * (((n : Rat) - (k : Rat) - 1) * B) := by
            nlinarith [hrecB]
          rw [hBsubst]
        _ =
          2 * (n : Rat) * B +
            ((3 : Rat) - 2 * (n : Rat)) *
              (((k : Rat) + 2) * B - (2 * (n : Rat) - (k : Rat) - 1) * C) := by
          ring
    -- Rewrite the residual linear form in B,C via the row recurrence.
    have hlin :
        ((k : Rat) + 2) * B - (2 * (n : Rat) - (k : Rat) - 1) * C =
          ((1 : Rat) - (n : Rat) * (k : Rat)) * C / ((k : Rat) + 1) := by
      field_simp [hk1pos]
      nlinarith [hrecC]
    have hBform : B = ((n : Rat) - (k : Rat)) * C / ((k : Rat) + 1) := by
      field_simp [hk1pos]
      linarith [hrecC]
    rw [hraw, hlin, hBform]
    field_simp [hk1pos]
    ring
  have hCnonneg : 0 ≤C := by
    unfold C; exact_mod_cast Nat.zero_le _
  have hk1pos : 0 < (k : Rat) + 1 := by positivity
  have hpoly :
      0 ≤        (n : Rat) * (k : Rat) * (2 * (n : Rat) - 5) +
          2 * (n : Rat) * ((n : Rat) - 1) + 3 := by
    have hn3 : (3 : Rat) ≤(n : Rat) := by exact_mod_cast (show 3 ≤n by omega)
    have hk0 : (0 : Rat) ≤(k : Rat) := by exact_mod_cast Nat.zero_le k
    have hn0 : (0 : Rat) ≤(n : Rat) := by exact_mod_cast Nat.zero_le n
    -- For n >= 3 one has 2n-5 >= 1 > 0, so every summand is nonnegative.
    have hfac : (0 : Rat) ≤2 * (n : Rat) - 5 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg hn0 hk0) hfac,
      mul_nonneg (show (0 : Rat) ≤2 * (n : Rat) by positivity)
        (show (0 : Rat) ≤(n : Rat) - 1 by nlinarith)]
  have hnum_nonneg :
      0 ≤        ((n : Rat) * (k : Rat) * (2 * (n : Rat) - 5) +
            2 * (n : Rat) * ((n : Rat) - 1) + 3) * C :=
    mul_nonneg hpoly hCnonneg
  have hdiff_nonneg :
      0 ≤        ((k : Rat) + 2) *
            (A1 - 2 * B1 + ((3 : Rat) - 2 * (n : Rat)) * B) -
          (2 * (n : Rat) - (k : Rat) - 1) *
            (A - 2 * B + ((3 : Rat) - 2 * (n : Rat)) * C) := by
    rw [hkey]
    exact div_nonneg hnum_nonneg (le_of_lt hk1pos)
  -- Reinterpret the nonnegative difference as the desired cross-multiplied bound.
  dsimp [A, B, C, A1, B1] at hdiff_nonneg
  linarith

/-- Nat form of the U-side interior lower reference bound. -/
theorem interior_U_lower_reference_bound {n k : Nat}
    (hk : 4 <= k) (hkn : k + 2 <= n) :
    referenceNumerator n k * prevCoeff (U n) k <=
      referenceDenominator k * U n k := by
  have hprev : prevCoeff (U n) k = U n (k - 1) := by
    have hk' : k = (k - 1) + 1 := by omega
    rw [hk']; rfl
  rw [hprev]
  have h := interior_U_lower_reference_bound_rat (n := n) (k := k) hk hkn
  exact_mod_cast h

/-! ## V-side interior reference bound -/

/--
The retained endpoint lower bound for `q_{k-2}` is at least the
manuscript's threshold for the `V`-side reference ratio.  The calculation
uses the positive polynomial `Q(k,s)` with `s = n - k - 2`.
-/
theorem interior_V_lower_bound_ge_threshold_rat {n k : Nat}
    (hk : 5 <= k) (hkn : k + 2 <= n) :
    (n : Rat) * ((n : Rat) - 1) * ((k : Rat) - 1) / (((n : Rat) - (k : Rat)) + 2) >=
      (n : Rat) * ((k : Rat) ^ 2 * (n : Rat) + 2 * (k : Rat) ^ 2 -
        7 * (k : Rat) * (n : Rat) - 2 * (k : Rat) - 6 * (n : Rat) - 6) /
          ((k : Rat) * (2 * (n : Rat) + 1)) := by
  let s : Nat := n - k - 2
  have hs : (n : Rat) = (k : Rat) + (s : Rat) + 2 := by
    have hsNat : k + s + 2 = n := by
      dsimp [s]
      omega
    exact_mod_cast hsNat.symm
  have hden1 : ((n : Rat) - (k : Rat)) + 2 ≠ 0 := by
    have hpos : 0 < ((n : Rat) - (k : Rat)) + 2 := by
      have hlt : (k : Rat) < (n : Rat) := by
        exact_mod_cast (show k < n by omega)
      linarith
    positivity
  have hden2 : (k : Rat) * (2 * (n : Rat) + 1) ≠ 0 := by
    positivity
  have hgap :
      (n : Rat) * ((n : Rat) - 1) * ((k : Rat) - 1) / (((n : Rat) - (k : Rat)) + 2) -
        (n : Rat) * ((k : Rat) ^ 2 * (n : Rat) + 2 * (k : Rat) ^ 2 -
          7 * (k : Rat) * (n : Rat) - 2 * (k : Rat) - 6 * (n : Rat) - 6) /
            ((k : Rat) * (2 * (n : Rat) + 1)) =
        (n : Rat) * (interiorVPoly k s : Rat) /
          ((((n : Rat) - (k : Rat)) + 2) * (k : Rat) * (2 * (n : Rat) + 1)) := by
    rw [hs]
    have hks : (k : Rat) * (2 * ((k : Rat) + (s : Rat) + 2) + 1) ≠ 0 := by
      positivity
    have hs2 : ((k : Rat) + (s : Rat) + 2 - (k : Rat)) + 2 ≠ 0 := by
      ring_nf
      have hpos : 0 < (s : Rat) + 4 := by
        positivity
      positivity
    have hcoef1 : 6 <= k ^ 2 + 5 * k := by
      nlinarith [sq_nonneg (k : Rat), (show (5 : Rat) <= k by exact_mod_cast hk)]
    have hcoef2 : 42 <= 3 * k ^ 3 + 2 * k ^ 2 + 43 * k := by
      nlinarith [sq_nonneg (k : Rat), (show (5 : Rat) <= k by exact_mod_cast hk)]
    unfold interiorVPoly
    norm_num
    field_simp [hs2, hks]
    ring
  have hpoly : 0 < (interiorVPoly k s : Rat) := by
    exact_mod_cast interiorVPoly_positive k s
  have hnum : 0 <= (n : Rat) * (interiorVPoly k s : Rat) := by
    positivity
  have hdenpos :
      0 < (((n : Rat) - (k : Rat)) + 2) * (k : Rat) * (2 * (n : Rat) + 1) := by
    have hnk : 0 < ((n : Rat) - (k : Rat)) + 2 := by
      have hlt : (k : Rat) < (n : Rat) := by
        exact_mod_cast (show k < n by omega)
      linarith
    have hkpos : 0 < (k : Rat) := by exact_mod_cast (show 0 < k by omega)
    positivity
  have hnonneg :
      0 <=
        (n : Rat) * (interiorVPoly k s : Rat) /
          ((((n : Rat) - (k : Rat)) + 2) * (k : Rat) * (2 * (n : Rat) + 1)) := by
    positivity
  linarith

/--
Combined interior `V`-side estimate: the retained endpoint lower bound for
`q_{k-2}` implies the threshold inequality needed for the `V` reference ratio.
-/
theorem interior_V_q_ge_threshold_rat {n k : Nat}
    (hk : 5 <= k) (hkn : k + 2 <= n) :
    (n : Rat) * ((k : Rat) ^ 2 * (n : Rat) + 2 * (k : Rat) ^ 2 -
      7 * (k : Rat) * (n : Rat) - 2 * (k : Rat) - 6 * (n : Rat) - 6) /
        ((k : Rat) * (2 * (n : Rat) + 1)) <=
      (c n (k - 2) : Rat) / (a n (k - 2) : Rat) := by
  have hthreshold := interior_V_lower_bound_ge_threshold_rat (n := n) (k := k) hk hkn
  have hq := interior_V_q_lower_bound_rat (n := n) (k := k) hk hkn
  exact le_trans hthreshold hq

/-- Closed form for `V n k` using Vandermonde in the interior range `3 <= k`. -/
private theorem interior_V_closed_form_rat {n k : Nat} (hk : 3 <= k) (hkn : k + 2 <= n) :
    (V n k : Rat) =
      (Nat.choose (2 * n) (k + 1) : Rat) -
        2 * (Nat.choose n (k + 1) : Rat) +
        (n : Rat) * (Nat.choose n k : Rat) := by
  have hc := c_interior_eq_choose_sub_corrections_rat (n := n) (j := k - 1) (by omega : 2 <= k - 1)
  have hc_simp : (c n (k - 1) : Rat) = (Nat.choose (2 * n) (k + 1) : Rat) - 
      2 * (Nat.choose n (k + 1) : Rat) -
      2 * (n : Rat) * (Nat.choose n k : Rat) := by
    simpa [show (k - 1 : Nat) + 1 = k by omega,
      show (k - 1 : Nat) + 2 = k + 1 by omega] using hc
  have hfk_val : (fCoeff n (k - 1) : Rat) = (Nat.choose n k : Rat) := by
    have hpos : 1 <= k - 1 := by omega
    rw [fCoeff_eq_a_of_one_le hpos, a]
    rw [show k - 1 + 1 = k by omega]
  have hk0 : k ≠ 0 := by omega
  have hV_formula : V n k = U n (k - 1) + 3 * (n - 1) * fCoeff n (k - 1) := by
    cases k
    · exact (hk0 rfl).elim
    · rename_i j; rfl
  rw [hV_formula]
  unfold U
  push_cast
  simp [hc_simp, hfk_val]
  have hnminus : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
    have hInt : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
    exact_mod_cast hInt
  rw [hnminus]
  ring

/-- Closed form for `V n (k-1)` in the interior range `4 <= k`. -/
private theorem interior_V_pred_closed_form_rat {n k : Nat} (hk : 4 <= k) (hkn : k + 2 <= n) :
    (V n (k - 1) : Rat) =
      (Nat.choose (2 * n) k : Rat) -
        2 * (Nat.choose n k : Rat) +
        (n : Rat) * (Nat.choose n (k - 1) : Rat) := by
  have hc := c_interior_eq_choose_sub_corrections_rat (n := n) (j := k - 2) (by omega : 2 <= k - 2)
  have hapred : (a n (k - 2) : Rat) = (Nat.choose n (k - 1) : Rat) := by
    dsimp [a]
    rw [show k - 2 + 1 = k - 1 by omega]
  have hfkpred : (fCoeff n (k - 2) : Rat) = (Nat.choose n (k - 1) : Rat) := by
    have hpos : 1 <= k - 2 := by omega
    rw [fCoeff_eq_a_of_one_le hpos, a]
    rw [show k - 2 + 1 = k - 1 by omega]
  -- V is defined by pattern matching; k >= 3 ensures k-1 >= 2 > 0
  have hk0 : k - 1 ≠ 0 := by omega
  have hV_formula : V n (k - 1) = U n (k - 2) + 3 * (n - 1) * fCoeff n (k - 2) := by
    have : k - 1 = (k - 2) + 1 := by omega
    rw [this]
    rfl
  rw [hV_formula]
  unfold U
  push_cast
  have hc_simp : (c n (k - 2) : Rat) = (Nat.choose (2 * n) k : Rat) -
      2 * (Nat.choose n k : Rat) -
      2 * (n : Rat) * (Nat.choose n (k - 1) : Rat) := by
    simpa [show (k - 2 : Nat) + 1 = k - 1 by omega,
      show (k - 2 : Nat) + 2 = k by omega] using hc
  rw [hc_simp, hfkpred]
  have hnminus : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
    have hInt : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
    exact_mod_cast hInt
  rw [hnminus]
  ring

private theorem interior_V_cleared_algebra
    (n k A B C D E c a Vk Vp : Rat)
    (hD : (k + 1) * D = (2 * n - k) * A)
    (hE : (k + 1) * E = (n - k) * B)
    (hB : k * B = (n - k + 1) * C)
    (hc : c = A - 2 * B - 2 * n * C)
    (ha : a = C)
    (hVk : Vk = D - 2 * E + n * B)
    (hVp : Vp = A - 2 * B + n * C) :
    (k + 1) *
        (k * (k + 1) *
          ((k + 2) * Vk - (2 * n - k - 1) * Vp)) =
      (k + 1) *
        (k * (2 * n + 1) * c -
          a * n * (k ^ 2 * n + 2 * k ^ 2 - 7 * k * n - 2 * k - 6 * n - 6)) := by
  subst Vk
  subst Vp
  subst c
  subst a
  calc
    (k + 1) *
        (k * (k + 1) *
          ((k + 2) * (D - 2 * E + n * B) -
            (2 * n - k - 1) * (A - 2 * B + n * C))) =
      k * (k + 1) *
        ((k + 2) * ((k + 1) * D - 2 * ((k + 1) * E) + n * ((k + 1) * B)) -
          (k + 1) * ((2 * n - k - 1) * (A - 2 * B + n * C))) := by ring
    _ =
      k * (k + 1) *
        ((k + 2) * ((2 * n - k) * A - 2 * ((n - k) * B) + n * ((k + 1) * B)) -
          (k + 1) * ((2 * n - k - 1) * (A - 2 * B + n * C))) := by
      rw [hD, hE]
    _ =
      (k + 1) *
        (k * (2 * n + 1) * (A - 2 * B - 2 * n * C) -
          C * n * (k ^ 2 * n + 2 * k ^ 2 - 7 * k * n - 2 * k - 6 * n - 6)) := by
      apply sub_eq_zero.mp
      calc
        k * (k + 1) *
              ((k + 2) * ((2 * n - k) * A - 2 * ((n - k) * B) + n * ((k + 1) * B)) -
                (k + 1) * ((2 * n - k - 1) * (A - 2 * B + n * C))) -
            (k + 1) *
              (k * (2 * n + 1) * (A - 2 * B - 2 * n * C) -
                C * n * (k ^ 2 * n + 2 * k ^ 2 - 7 * k * n - 2 * k - 6 * n - 6))
            =
          n * (k + 1) * (k + 2) * (k + 3) * (k * B - (n - k + 1) * C) := by
          ring_nf
        _ = 0 := by
          rw [hB]
          ring

private theorem choose_two_mul_step_rat {n k : Nat} (hk : k <= 2 * n) :
    ((k : Rat) + 1) * (Nat.choose (2 * n) (k + 1) : Rat) =
      (2 * (n : Rat) - (k : Rat)) * (Nat.choose (2 * n) k : Rat) := by
  have hrecNat := Nat.choose_succ_right_eq (2 * n) k
  have hrec :
      (Nat.choose (2 * n) (k + 1) : Rat) * ((k + 1 : Nat) : Rat) =
        (Nat.choose (2 * n) k : Rat) * ((2 * n - k : Nat) : Rat) := by
    exact_mod_cast hrecNat
  have hk1 : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by norm_num
  have hsub : ((2 * n - k : Nat) : Rat) = 2 * (n : Rat) - (k : Rat) := by
    have hInt : ((2 * n - k : Nat) : Int) = 2 * (n : Int) - (k : Int) := by omega
    exact_mod_cast hInt
  rw [hk1, hsub] at hrec
  simpa [mul_comm, mul_left_comm, mul_assoc] using hrec

private theorem choose_row_step_rat {n k : Nat} (hk : k <= n) :
    ((k : Rat) + 1) * (Nat.choose n (k + 1) : Rat) =
      ((n : Rat) - (k : Rat)) * (Nat.choose n k : Rat) := by
  have hrecNat := Nat.choose_succ_right_eq n k
  have hrec :
      (Nat.choose n (k + 1) : Rat) * ((k + 1 : Nat) : Rat) =
        (Nat.choose n k : Rat) * ((n - k : Nat) : Rat) := by
    exact_mod_cast hrecNat
  have hk1 : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by norm_num
  have hsub : ((n - k : Nat) : Rat) = (n : Rat) - (k : Rat) := by
    have hInt : ((n - k : Nat) : Int) = (n : Int) - (k : Int) := by omega
    exact_mod_cast hInt
  rw [hk1, hsub] at hrec
  simpa [mul_comm, mul_left_comm, mul_assoc] using hrec

private theorem choose_row_pred_step_rat {n k : Nat} (hk : 1 <= k) (hkn : k <= n) :
    (k : Rat) * (Nat.choose n k : Rat) =
      (((n : Rat) - (k : Rat)) + 1) * (Nat.choose n (k - 1) : Rat) := by
  have h := choose_row_step_rat (n := n) (k := k - 1) (by omega)
  have hkminus : ((k - 1 : Nat) : Rat) + 1 = (k : Rat) := by
    have hcast : ((k - 1 : Nat) : Rat) = (k : Rat) - 1 := by
      have hInt : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
      exact_mod_cast hInt
    rw [hcast]
    ring
  have hden : (n : Rat) - ((k - 1 : Nat) : Rat) = ((n : Rat) - (k : Rat)) + 1 := by
    have hcast : ((k - 1 : Nat) : Rat) = (k : Rat) - 1 := by
      have hInt : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
      exact_mod_cast hInt
    rw [hcast]
    ring
  rw [show k - 1 + 1 = k by omega, hkminus, hden] at h
  exact h

/-- Cleared-denominator formula for the V-side interior reference bound. -/
private theorem interior_V_formula_cleared_rat {n k : Nat}
    (hk : 5 <= k) (hkn : k + 2 <= n) :
    (k : Rat) * ((k : Rat) + 1) *
        ((referenceDenominator k : Rat) * (V n k : Rat) -
          (referenceNumerator n k : Rat) * (V n (k - 1) : Rat)) =
      (k : Rat) * (2 * (n : Rat) + 1) * (c n (k - 2) : Rat) -
        (a n (k - 2) : Rat) * (n : Rat) *
          ((k : Rat) ^ 2 * (n : Rat) + 2 * (k : Rat) ^ 2 -
            7 * (k : Rat) * (n : Rat) - 2 * (k : Rat) - 6 * (n : Rat) - 6) := by
  have hVk := interior_V_closed_form_rat (n := n) (k := k) (by omega) hkn
  have hVkpred := interior_V_pred_closed_form_rat (n := n) (k := k) (by omega) hkn
  have hck := c_interior_eq_choose_sub_corrections_rat (n := n) (j := k - 2)
    (by omega : 2 <= k - 2)
  have ha_val : (a n (k - 2) : Rat) = (Nat.choose n (k - 1) : Rat) := by
    dsimp [a]
    rw [show k - 2 + 1 = k - 1 by omega]
  have hck_val :
      (c n (k - 2) : Rat) =
        (Nat.choose (2 * n) k : Rat) -
          2 * (Nat.choose n k : Rat) -
          2 * (n : Rat) * (Nat.choose n (k - 1) : Rat) := by
    simpa [show (k - 2 : Nat) + 1 = k - 1 by omega,
      show (k - 2 : Nat) + 2 = k by omega] using hck
  have hD := choose_two_mul_step_rat (n := n) (k := k) (by omega)
  have hE := choose_row_step_rat (n := n) (k := k) (by omega)
  have hB := choose_row_pred_step_rat (n := n) (k := k) (by omega) (by omega)
  have hnumcast : ((2 * n - k - 1 : Nat) : Rat) = 2 * (n : Rat) - (k : Rat) - 1 := by
    have hInt : ((2 * n - k - 1 : Nat) : Int) = 2 * (n : Int) - (k : Int) - 1 := by
      omega
    exact_mod_cast hInt
  unfold referenceDenominator referenceNumerator
  rw [hnumcast, hVk, hVkpred, hck_val, ha_val]
  norm_num
  exact
    (mul_left_cancel₀ (show ((k : Rat) + 1) ≠ 0 by positivity))
      (interior_V_cleared_algebra
        (n := (n : Rat)) (k := (k : Rat))
        (A := (Nat.choose (2 * n) k : Rat))
        (B := (Nat.choose n k : Rat))
        (C := (Nat.choose n (k - 1) : Rat))
        (D := (Nat.choose (2 * n) (k + 1) : Rat))
        (E := (Nat.choose n (k + 1) : Rat))
        (c := (Nat.choose (2 * n) k : Rat) -
          2 * (Nat.choose n k : Rat) -
          2 * (n : Rat) * (Nat.choose n (k - 1) : Rat))
        (a := (Nat.choose n (k - 1) : Rat))
        (Vk := (Nat.choose (2 * n) (k + 1) : Rat) -
          2 * (Nat.choose n (k + 1) : Rat) +
          (n : Rat) * (Nat.choose n k : Rat))
        (Vp := (Nat.choose (2 * n) k : Rat) -
          2 * (Nat.choose n k : Rat) +
          (n : Rat) * (Nat.choose n (k - 1) : Rat))
        hD hE hB rfl rfl rfl rfl)

/--
Algebraic bridge for the final `V`-side interior reference bound.  Once the
cleared identity corresponding to the manuscript's displayed formula for
`V_k/V_{k-1} - M_k` is supplied, the verified threshold for `q_{k-2}` implies
the cross-multiplied reference estimate.
-/
theorem interior_V_reference_bound_rat_of_cleared_formula {n k : Nat}
    (hk : 5 <= k) (hkn : k + 2 <= n)
    (hformula :
      (k : Rat) * ((k : Rat) + 1) *
        ((referenceDenominator k : Rat) * (V n k : Rat) -
          (referenceNumerator n k : Rat) * (V n (k - 1) : Rat)) =
      (k : Rat) * (2 * (n : Rat) + 1) * (c n (k - 2) : Rat) -
        (a n (k - 2) : Rat) * (n : Rat) *
          ((k : Rat) ^ 2 * (n : Rat) + 2 * (k : Rat) ^ 2 -
            7 * (k : Rat) * (n : Rat) - 2 * (k : Rat) -
              6 * (n : Rat) - 6)) :
    (referenceNumerator n k : Rat) * (V n (k - 1) : Rat) <=
      (referenceDenominator k : Rat) * (V n k : Rat) := by
  have hq := interior_V_q_ge_threshold_rat (n := n) (k := k) hk hkn
  have hapos : 0 < (a n (k - 2) : Rat) := by
    exact_mod_cast a_pos (by omega : k - 2 + 1 <= n)
  have hkpos : 0 < (k : Rat) := by
    exact_mod_cast (show 0 < k by omega)
  have h2n1pos : 0 < 2 * (n : Rat) + 1 := by positivity
  have hmulpos : 0 < (k : Rat) * (2 * (n : Rat) + 1) := by positivity
  let P : Rat :=
    (k : Rat) ^ 2 * (n : Rat) + 2 * (k : Rat) ^ 2 -
      7 * (k : Rat) * (n : Rat) - 2 * (k : Rat) - 6 * (n : Rat) - 6
  have hRHS_nonneg :
      0 <=
        (k : Rat) * (2 * (n : Rat) + 1) * (c n (k - 2) : Rat) -
          (a n (k - 2) : Rat) * (n : Rat) * P := by
    have hscale_nonneg :
        0 <= (a n (k - 2) : Rat) * ((k : Rat) * (2 * (n : Rat) + 1)) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_right hq hscale_nonneg
    have hsimplLHS :
        ((n : Rat) * P / ((k : Rat) * (2 * (n : Rat) + 1))) *
          ((a n (k - 2) : Rat) * ((k : Rat) * (2 * (n : Rat) + 1))) =
        (a n (k - 2) : Rat) * (n : Rat) * P := by
      field_simp [ne_of_gt hmulpos]
    have hsimplRHS :
        ((c n (k - 2) : Rat) / (a n (k - 2) : Rat)) *
          ((a n (k - 2) : Rat) * ((k : Rat) * (2 * (n : Rat) + 1))) =
        (k : Rat) * (2 * (n : Rat) + 1) * (c n (k - 2) : Rat) := by
      field_simp [ne_of_gt hapos]
    rw [show
        (n : Rat) * P / ((k : Rat) * (2 * (n : Rat) + 1)) =
          (n : Rat) * ((k : Rat) ^ 2 * (n : Rat) + 2 * (k : Rat) ^ 2 -
            7 * (k : Rat) * (n : Rat) - 2 * (k : Rat) -
              6 * (n : Rat) - 6) / ((k : Rat) * (2 * (n : Rat) + 1)) by
        dsimp [P]]
      at hmul
    rw [hsimplLHS, hsimplRHS] at hmul
    have hmul' := hmul
    dsimp [P] at hmul' ⊢
    ring_nf at hmul' ⊢
    linarith
  let D : Rat :=
    (referenceDenominator k : Rat) * (V n k : Rat) -
      (referenceNumerator n k : Rat) * (V n (k - 1) : Rat)
  have hfactor_pos : 0 < (k : Rat) * ((k : Rat) + 1) := by positivity
  have hfactorD_nonneg : 0 <= (k : Rat) * ((k : Rat) + 1) * D := by
    dsimp [D]
    rw [hformula]
    exact hRHS_nonneg
  have hD_nonneg : 0 <= D := by
    have hdiv := div_nonneg hfactorD_nonneg (le_of_lt hfactor_pos)
    have hcancel :
        ((k : Rat) * ((k : Rat) + 1) * D) / ((k : Rat) * ((k : Rat) + 1)) = D := by
      field_simp [ne_of_gt hfactor_pos]
    simpa [hcancel] using hdiv
  dsimp [D] at hD_nonneg
  linarith

/-- The `V`-side binomial reference bound throughout the interior window. -/
theorem interior_V_reference_bound_rat {n k : Nat}
    (hk : 5 <= k) (hkn : k + 2 <= n) :
    (referenceNumerator n k : Rat) * (V n (k - 1) : Rat) <=
      (referenceDenominator k : Rat) * (V n k : Rat) := by
  exact interior_V_reference_bound_rat_of_cleared_formula (n := n) (k := k) hk hkn
    (interior_V_formula_cleared_rat (n := n) (k := k) hk hkn)

/-- Nat form of the `V`-side binomial reference bound in the interior window. -/
theorem interior_V_reference_bound {n k : Nat}
    (hk : 5 <= k) (hkn : k + 2 <= n) :
    referenceNumerator n k * prevCoeff (V n) k <=
      referenceDenominator k * V n k := by
  have hprev : prevCoeff (V n) k = V n (k - 1) := by
    have hk' : k = (k - 1) + 1 := by omega
    rw [hk']
    rfl
  rw [hprev]
  have h := interior_V_reference_bound_rat (n := n) (k := k) hk hkn
  exact_mod_cast h

/-- The second synchronized cross inequality throughout the interior window. -/
theorem secondSyncCross_interior {n k : Nat}
    (hk : 5 <= k) (hkn : k + 2 <= n) :
    SecondSyncCross (U n) (V n) k := by
  apply secondSyncCross_of_binomial_reference_bounds
  · exact referenceNumerator_positive_of_le (by omega) (by omega)
  · exact interior_U_reference_bound hk hkn
  · exact interior_V_reference_bound hk hkn

/-! ## V-side interior upper reference bound -/

/-- Closed form for `V n (k+1)` in the interior range, shifted from `interior_V_closed_form_rat`. -/
private theorem interior_V_succ_closed_form_rat {n k : Nat} (hk : 4 <= k) (hkn : k + 3 <= n) :
    (V n (k + 1) : Rat) =
      (Nat.choose (2 * n) (k + 2) : Rat) -
        2 * (Nat.choose n (k + 2) : Rat) +
        (n : Rat) * (Nat.choose n (k + 1) : Rat) := by
  have h := interior_V_closed_form_rat (n := n) (k := k + 1) (by omega) (by omega)
  simpa [add_comm, add_left_comm, add_assoc] using h

/--
The upper reference-ratio estimate on the `V` side in the strict interior
window `5 <= k` with `k+3 <= n`.  This is the dual of the lower bound proved
in `interior_V_reference_bound_rat`.

The proof uses the Vandermonde closed forms and binomial recurrences to
reduce the inequality to `n*(k-2) + 2k - 1 >= 0`, which holds for all
`k >= 2`.
-/
theorem interior_V_upper_reference_bound_rat {n k : Nat}
    (hk : 5 <= k) (hkn : k + 3 <= n) :
    (referenceDenominator k : Rat) * (V n (k + 1) : Rat) <=
      (referenceNumerator n k : Rat) * (V n k : Rat) := by
  unfold referenceDenominator referenceNumerator
  have hnumcast : ((2 * n - k - 1 : Nat) : Rat) = 2 * (n : Rat) - (k : Rat) - 1 := by
    have hInt : ((2 * n - k - 1 : Nat) : Int) = 2 * (n : Int) - (k : Int) - 1 := by omega
    exact_mod_cast hInt
  rw [hnumcast]
  have hVk := interior_V_closed_form_rat (n := n) (k := k) (by omega) (by omega)
  have hVk1 := interior_V_succ_closed_form_rat (n := n) (k := k) (by omega) hkn
  rw [hVk, hVk1]
  push_cast
  -- Goal: (k+2)*(A1 - 2*B1 + n*B) <= (2n-k-1)*(A - 2*B + n*C)
  let A : Rat := (Nat.choose (2 * n) (k + 1) : Rat)
  let B : Rat := (Nat.choose n (k + 1) : Rat)
  let C : Rat := (Nat.choose n k : Rat)
  let A1 : Rat := (Nat.choose (2 * n) (k + 2) : Rat)
  let B1 : Rat := (Nat.choose n (k + 2) : Rat)
  -- Binomial recurrences
  have hrecA : (k + 2 : Rat) * A1 = (2 * (n : Rat) - (k : Rat) - 1) * A := by
    have hrecNat := Nat.choose_succ_right_eq (2 * n) (k + 1)
    have hrec : (A1 : Rat) * ((k + 2 : Nat) : Rat) =
        (A : Rat) * ((2 * n - (k + 1) : Nat) : Rat) := by
      unfold A1 A; exact_mod_cast hrecNat
    have hk2 : ((k + 2 : Nat) : Rat) = (k : Rat) + 2 := by norm_num
    have hsub : ((2 * n - (k + 1) : Nat) : Rat) = 2 * (n : Rat) - (k : Rat) - 1 := by
      have hInt : ((2 * n - (k + 1) : Nat) : Int) = 2 * (n : Int) - (k : Int) - 1 := by omega
      exact_mod_cast hInt
    rw [hk2, hsub] at hrec
    linarith
  have hrecB : (k + 2 : Rat) * B1 = ((n : Rat) - (k : Rat) - 1) * B := by
    have hrecNat := Nat.choose_succ_right_eq n (k + 1)
    have hrec : (B1 : Rat) * ((k + 2 : Nat) : Rat) =
        (B : Rat) * ((n - (k + 1) : Nat) : Rat) := by
      unfold B1 B; exact_mod_cast hrecNat
    have hk2 : ((k + 2 : Nat) : Rat) = (k : Rat) + 2 := by norm_num
    have hsub : ((n - (k + 1) : Nat) : Rat) = (n : Rat) - (k : Rat) - 1 := by
      have hInt : ((n - (k + 1) : Nat) : Int) = (n : Int) - (k : Int) - 1 := by omega
      exact_mod_cast hInt
    rw [hk2, hsub] at hrec
    linarith
  have hrecC : (k + 1 : Rat) * B = ((n : Rat) - (k : Rat)) * C := by
    have hrecNat := Nat.choose_succ_right_eq n k
    have hrec : (B : Rat) * ((k + 1 : Nat) : Rat) =
        (C : Rat) * ((n - k : Nat) : Rat) := by
      unfold B C; exact_mod_cast hrecNat
    have hk1 : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by norm_num
    have hsub : ((n - k : Nat) : Rat) = (n : Rat) - (k : Rat) := by
      have hInt : ((n - k : Nat) : Int) = (n : Int) - (k : Int) := by omega
      exact_mod_cast hInt
    rw [hk1, hsub] at hrec
    linarith
  -- Key algebraic reduction:
  -- (k+2)*V_{k+1} - (2n-k-1)*V_k = -(n)*((2n-k-1)*C - (k+4)*B)
  have hkey : ((k : Rat) + 2) * (A1 - 2 * B1 + (n : Rat) * B) -
      (2 * (n : Rat) - (k : Rat) - 1) * (A - 2 * B + (n : Rat) * C) =
      -((n : Rat) * ((2 * (n : Rat) - (k : Rat) - 1) * C - ((k : Rat) + 4) * B)) := by
    have hA : ((k : Rat) + 2) * A1 - (2 * (n : Rat) - (k : Rat) - 1) * A = 0 := by linarith
    have hB : -2 * ((k : Rat) + 2) * B1 + 2 * (2 * (n : Rat) - (k : Rat) - 1) * B =
        -2 * (((n : Rat) - (k : Rat) - 1) * B) + 2 * (2 * (n : Rat) - (k : Rat) - 1) * B := by
      nlinarith
    calc
      ((k : Rat) + 2) * (A1 - 2 * B1 + (n : Rat) * B) -
          (2 * (n : Rat) - (k : Rat) - 1) * (A - 2 * B + (n : Rat) * C) =
        (((k : Rat) + 2) * A1 - (2 * (n : Rat) - (k : Rat) - 1) * A) +
          (-2 * ((k : Rat) + 2) * B1 + 2 * (2 * (n : Rat) - (k : Rat) - 1) * B) +
          (((k : Rat) + 2) * (n : Rat) * B - (2 * (n : Rat) - (k : Rat) - 1) * (n : Rat) * C) := by
        ring
      _ = (0) +
          (-2 * (((n : Rat) - (k : Rat) - 1) * B) + 2 * (2 * (n : Rat) - (k : Rat) - 1) * B) +
          ((n : Rat) * ((k : Rat) + 2) * B - (n : Rat) * (2 * (n : Rat) - (k : Rat) - 1) * C) := by
        rw [hA, hB]
        ring
      _ = (-2 * ((n : Rat) - (k : Rat) - 1) + 2 * (2 * (n : Rat) - (k : Rat) - 1) +
          (n : Rat) * ((k : Rat) + 2)) * B -
          (n : Rat) * (2 * (n : Rat) - (k : Rat) - 1) * C := by
        ring
      _ = ((n : Rat) * ((k : Rat) + 4)) * B - (n : Rat) * (2 * (n : Rat) - (k : Rat) - 1) * C := by
        ring_nf
      _ = (n : Rat) * (((k : Rat) + 4) * B - (2 * (n : Rat) - (k : Rat) - 1) * C) := by ring
      _ = -((n : Rat) * ((2 * (n : Rat) - (k : Rat) - 1) * C - ((k : Rat) + 4) * B)) := by ring
  -- From hkey: (2n-k-1)*V_k - (k+2)*V_{k+1} = n*((2n-k-1)*C - (k+4)*B)
  -- The upper bound (k+2)*V_{k+1} <= (2n-k-1)*V_k is equivalent to
  -- n*((2n-k-1)*C - (k+4)*B) >= 0, which is htarget below.
  have hCnonneg : 0 ≤C := by
    unfold C; exact_mod_cast Nat.zero_le _
  have hn_nonneg : 0 ≤(n : Rat) := by exact_mod_cast Nat.zero_le n
  have hkplus_pos : 0 < (k : Rat) + 1 := by positivity
  have hpoly_num : 0 ≤(2 * (n : Rat) - (k : Rat) - 1) * ((k : Rat) + 1) -
      ((k : Rat) + 4) * ((n : Rat) - (k : Rat)) := by
    have hk2 : 2 ≤(k : Rat) := by exact_mod_cast (show 2 ≤k by omega)
    nlinarith
  have hD_nonneg : 0 ≤(2 * (n : Rat) - (k : Rat) - 1) * C - ((k : Rat) + 4) * B := by
    have h_eq : (2 * (n : Rat) - (k : Rat) - 1) * C - ((k : Rat) + 4) * B =
        (C * ((2 * (n : Rat) - (k : Rat) - 1) * ((k : Rat) + 1) -
          ((k : Rat) + 4) * ((n : Rat) - (k : Rat)))) / ((k : Rat) + 1) := by
      field_simp [hkplus_pos.ne.symm]
      nlinarith [hrecC]
    rw [h_eq]
    refine div_nonneg (mul_nonneg hCnonneg hpoly_num) (by positivity)
  have htarget : (n : Rat) * ((2 * (n : Rat) - (k : Rat) - 1) * C - ((k : Rat) + 4) * B) >= 0 :=
    mul_nonneg hn_nonneg hD_nonneg
  -- From hkey: (k+2)*V_{k+1} - (2n-k-1)*V_k = -(n)*D where D >= 0
  -- So (2n-k-1)*V_k - (k+2)*V_{k+1} = n*D >= 0, giving the upper bound
  have hpos : 0 <= (2 * (n : Rat) - (k : Rat) - 1) * (A - 2 * B + (n : Rat) * C) -
      ((k : Rat) + 2) * (A1 - 2 * B1 + (n : Rat) * B) := by
    have heq : (2 * (n : Rat) - (k : Rat) - 1) * (A - 2 * B + (n : Rat) * C) -
        ((k : Rat) + 2) * (A1 - 2 * B1 + (n : Rat) * B) =
        (n : Rat) * ((2 * (n : Rat) - (k : Rat) - 1) * C - ((k : Rat) + 4) * B) := by
      linarith
    rw [heq]
    exact htarget
  linarith

/-- Nat form of the V-side interior upper reference bound (strict interior). -/
theorem interior_V_upper_reference_bound {n k : Nat}
    (hk : 5 <= k) (hkn : k + 3 <= n) :
    referenceDenominator k * V n (k + 1) <=
      referenceNumerator n k * V n k := by
  have h := interior_V_upper_reference_bound_rat (n := n) (k := k) hk hkn
  exact_mod_cast h

end ThetaNNNOne
