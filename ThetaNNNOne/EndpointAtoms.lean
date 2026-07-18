import ThetaNNNOne.CoreLogConcavity
import ThetaNNNOne.PartialSynchronization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Endpoint-atom stability: `R ~_p T`

Following Lemma (Stability under the two endpoint atoms) in `main.tex`.
-/

namespace ThetaNNNOne

/-! ## Coefficient identifications -/

theorem R_eq_U_of_ne_zero {n k : Nat} (hk : k ≠ 0) : R n k = U n k := by
  simp [R, hk]

theorem T_eq_V_of_ne_one {n k : Nat} (hk : k ≠ 1) : T n k = V n k := by
  simp [T, hk]

theorem R_succ_eq_U (n k : Nat) : R n (k + 1) = U n (k + 1) := by
  simp [R]

/-! ## Closed forms -/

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

/-! ## Log-concavity of `R` and `T` -/

theorem R_one_logConcave {n : Nat} (hn : 2 <= n) :
    R n 1 * R n 1 >= prevCoeff (R n) 1 * R n 2 := by
  have hprev : prevCoeff (R n) 1 = 3 := by simp [prevCoeff, R_zero]
  rw [hprev, R_one, R_two]
  simp only [fCoeff_succ]
  by_cases hn3 : 3 <= n
  · have hRat :
        ((3 * (a n 1 * a n 1 + 3 * a n 2) : Nat) : Rat) <=
          (((3 * a n 1) * (3 * a n 1) : Nat) : Rat) := by
      push_cast
      rw [a_one_closed_rat (n := n) (by omega), a_two_closed_rat (n := n) hn3]
      have hnrat : 2 <= (n : Rat) := by exact_mod_cast hn
      have hquad : 0 <= (n : Rat) ^ 2 - 2 * (n : Rat) + 2 := by
        nlinarith [sq_nonneg ((n : Rat) - 1)]
      field_simp
      nlinarith
    exact_mod_cast hRat
  · interval_cases n <;> native_decide

theorem logConcave_R {n : Nat} (hn : 2 <= n) : LogConcave (R n) := by
  intro k
  cases k with
  | zero => simp [prevCoeff, R]
  | succ k =>
      cases k with
      | zero => exact R_one_logConcave hn
      | succ k =>
          have hU := (synchronized_core_all n).1 (k + 2)
          simp only [prevCoeff] at hU
          have hR1 : R n (k + 1) = U n (k + 1) := R_succ_eq_U n k
          have hR2 : R n (k + 2) = U n (k + 2) := by
            have h : k + 2 = k + 1 + 1 := by omega
            rw [h]; exact R_succ_eq_U n (k + 1)
          have hR3 : R n (k + 3) = U n (k + 3) := by
            have h : k + 3 = k + 2 + 1 := by omega
            rw [h]; exact R_succ_eq_U n (k + 2)
          simpa [prevCoeff, hR1, hR2, hR3, show (k + 1 + 1) = k + 2 by omega,
            show (k + 2 + 1) = k + 3 by omega] using hU

theorem T_two_logConcave {n : Nat} (hn : 2 <= n) :
    T n 2 * T n 2 >= prevCoeff (T n) 2 * T n 3 := by
  have hprev : prevCoeff (T n) 2 = T n 1 := rfl
  rw [hprev, T_one, T_two]
  have hT3 : T n 3 = V n 3 := T_eq_V_of_ne_one (by omega)
  rw [hT3, V_three]
  simp only [fCoeff_succ]
  by_cases hn3 : 3 <= n
  · have hRat :
        ((3 * n ^ 2 * (a n 1 * a n 1 + 3 * n * a n 2) : Nat) : Rat) <=
          (((3 * n * a n 1) * (3 * n * a n 1) : Nat) : Rat) := by
      push_cast
      rw [a_one_closed_rat (n := n) (by omega), a_two_closed_rat (n := n) hn3]
      have hnrat : 2 <= (n : Rat) := by exact_mod_cast hn
      field_simp
      nlinarith
    exact_mod_cast hRat
  · interval_cases n <;> native_decide

theorem logConcave_T {n : Nat} (hn : 2 <= n) : LogConcave (T n) := by
  intro k
  cases k with
  | zero => simp [prevCoeff, T]
  | succ k =>
      cases k with
      | zero => simp [prevCoeff, T]
      | succ k =>
          cases k with
          | zero => exact T_two_logConcave hn
          | succ k =>
              have hV := (synchronized_core_all n).2.1 (k + 3)
              simp only [prevCoeff] at hV
              have hT : T n (k + 3) = V n (k + 3) := T_eq_V_of_ne_one (by omega)
              have hTpred : T n (k + 2) = V n (k + 2) := T_eq_V_of_ne_one (by omega)
              have hTsucc : T n (k + 4) = V n (k + 4) := T_eq_V_of_ne_one (by omega)
              simpa [hT, hTpred, hTsucc, show (k + 2 + 1) = k + 3 by omega,
                show (k + 3 + 1) = k + 4 by omega] using hV

/-! ## Ratio monotonicity from log-concavity -/

theorem logConcave_ratio_le {x : Nat -> Nat} (hx : LogConcave x)
    {p qEnd : Nat} (hpq : p <= qEnd)
    (hpos : forall k, p <= k -> k <= qEnd + 1 -> 0 < x k) :
    x (p + 1) * x qEnd >= x p * x (qEnd + 1) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpq
  subst qEnd
  induction d with
  | zero =>
      exact Nat.le_of_eq (by ac_rfl)
  | succ d IH =>
      have hpq' : p <= p + d := Nat.le_add_right _ _
      have hpos' : forall k, p <= k -> k <= p + d + 1 -> 0 < x k := by
        intro k hk1 hk2
        exact hpos k hk1 (by omega)
      have IH' := IH hpq' hpos'
      have hlc : x (p + d + 1) * x (p + d + 1) >= x (p + d) * x (p + d + 2) := by
        simpa [prevCoeff, Nat.add_assoc] using hx (p + d + 1)
      have hrpos : 0 < x (p + d) := hpos (p + d) (by omega) (by omega)
      have hmul :
          (x (p + 1) * x (p + d)) * x (p + d + 1) >=
            (x p * x (p + d + 1)) * x (p + d + 1) :=
        Nat.mul_le_mul_right (x (p + d + 1)) IH'
      have hchain :
          x (p + d) * (x (p + 1) * x (p + d + 1)) >=
            x (p + d) * (x p * x (p + d + 2)) := by
        calc
          x (p + d) * (x (p + 1) * x (p + d + 1)) =
              (x (p + 1) * x (p + d)) * x (p + d + 1) := by ac_rfl
          _ >= (x p * x (p + d + 1)) * x (p + d + 1) := hmul
          _ = x p * (x (p + d + 1) * x (p + d + 1)) := by ac_rfl
          _ >= x p * (x (p + d) * x (p + d + 2)) := Nat.mul_le_mul_left _ hlc
          _ = x (p + d) * (x p * x (p + d + 2)) := by ac_rfl
      have := Nat.le_of_mul_le_mul_left hchain hrpos
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

/-! ## Layers `ell = 0` and `ell >= 3` -/

theorem partialSync_R_T_zero (n m : Nat) :
    R n m * T n 0 + R n 0 * T n m >=
      R n (m + 1) * prevCoeff (T n) 0 + prevCoeff (R n) 0 * T n (m + 1) := by
  simp [T_zero, R_zero, prevCoeff]

theorem partialSync_R_T_of_three_le_pos {n m ell : Nat}
    (hell : 3 <= ell) (hmell : ell <= m)
    (hU : 0 < U n ell) (hV : 0 < V n ell) :
    R n m * T n ell + R n ell * T n m >=
      R n (m + 1) * prevCoeff (T n) ell + prevCoeff (R n) ell * T n (m + 1) := by
  have hRell : R n ell = U n ell := R_eq_U_of_ne_zero (by omega)
  have hTell : T n ell = V n ell := T_eq_V_of_ne_one (by omega)
  have hRm : R n m = U n m := R_eq_U_of_ne_zero (by omega)
  have hTm : T n m = V n m := T_eq_V_of_ne_one (by omega)
  have hRm1 : R n (m + 1) = U n (m + 1) := R_succ_eq_U n m
  have hTm1 : T n (m + 1) = V n (m + 1) := T_eq_V_of_ne_one (by omega)
  have hprevR : prevCoeff (R n) ell = U n (ell - 1) := by
    have h : ell = (ell - 1) + 1 := by omega
    have hR : prevCoeff (R n) ell = R n (ell - 1) := by rw [h]; rfl
    rw [hR, R_eq_U_of_ne_zero (by omega)]
  have hprevT : prevCoeff (T n) ell = V n (ell - 1) := by
    have h : ell = (ell - 1) + 1 := by omega
    have hT : prevCoeff (T n) ell = T n (ell - 1) := by rw [h]; rfl
    rw [hT, T_eq_V_of_ne_one (by omega)]
  have hUV := partiallySynchronized_of_pos_layer (synchronized_core_all n)
    (by omega) hmell hU hV
  have hprevU : prevCoeff (U n) ell = U n (ell - 1) := by
    have h : ell = (ell - 1) + 1 := by omega
    rw [h]; rfl
  have hprevV : prevCoeff (V n) ell = V n (ell - 1) := by
    have h : ell = (ell - 1) + 1 := by omega
    rw [h]; rfl
  simpa [hRell, hTell, hRm, hTm, hRm1, hTm1, hprevR, hprevT, hprevU, hprevV] using hUV

theorem partialSync_R_T_of_three_le {n m ell : Nat}
    (hn : 2 <= n) (hell : 3 <= ell) (hmell : ell <= m) :
    R n m * T n ell + R n ell * T n m >=
      R n (m + 1) * prevCoeff (T n) ell + prevCoeff (R n) ell * T n (m + 1) := by
  by_cases hU : 0 < U n ell
  · by_cases hV : 0 < V n ell
    · exact partialSync_R_T_of_three_le_pos hell hmell hU hV
    · have hV0 : V n ell = 0 := by
        by_contra hne; exact hV (Nat.pos_of_ne_zero hne)
      have hTell : T n ell = 0 := by
        rw [T_eq_V_of_ne_one (by omega), hV0]
      have htail : 2 * n <= ell := by
        by_cases h2 : 2 <= ell
        · have : ¬ ell <= 2 * n - 1 := by
            intro hle
            exact hV ((V_positive_iff hn).mpr ⟨h2, hle⟩)
          omega
        · omega
      have hTm : T n m = 0 := T_eq_zero_of_two_mul_le (by omega)
      have hTm1 : T n (m + 1) = 0 := T_eq_zero_of_two_mul_le (by omega)
      have hprevT : prevCoeff (T n) ell = T n (ell - 1) := by
        have h : ell = (ell - 1) + 1 := by omega
        rw [h]; rfl
      have hRtail : R n (m + 1) = 0 :=
        R_eq_zero_of_two_mul_sub_one_le (by omega) (by omega)
      simp [hTell, hTm, hTm1, hprevT, hRtail]
  · have hU0 : U n ell = 0 := by
      by_contra hne; exact hU (Nat.pos_of_ne_zero hne)
    have hRell : R n ell = 0 := by
      rw [R_eq_U_of_ne_zero (by omega), hU0]
    have htail : 2 * n - 1 <= ell := by
      by_cases h1 : 1 <= ell
      · have : ¬ ell <= 2 * n - 2 := by
          intro hle
          exact hU ((U_positive_iff hn).mpr ⟨h1, hle⟩)
        omega
      · omega
    have hRm : R n m = 0 :=
      R_eq_zero_of_two_mul_sub_one_le (by omega) (by omega)
    have hRm1 : R n (m + 1) = 0 :=
      R_eq_zero_of_two_mul_sub_one_le (by omega) (by omega)
    have hprevR : prevCoeff (R n) ell = R n (ell - 1) := by
      have h : ell = (ell - 1) + 1 := by omega
      rw [h]; rfl
    have hTm1 : T n (m + 1) = 0 := T_eq_zero_of_two_mul_le (by omega)
    simp [hRell, hRm, hRm1, hprevR, hTm1]

/-! ## Layer `ell = 1` -/

/-- Cleared Pascal identity: `(m+1) * a_m = (n-m) * a_{m-1}` for `m >= 1`. -/
private theorem a_succ_mul_eq {n m : Nat} (hm : 1 <= m) :
    (m + 1) * a n m = (n - m) * a n (m - 1) := by
  simpa [a, Nat.mul_comm, show m - 1 + 1 = m by omega] using
    Nat.choose_succ_right_eq n m

/-- `3 * a_1 >= n` for `n >= 2`. -/
private theorem three_mul_a_one_ge (n : Nat) (hn : 2 <= n) :
    3 * a n 1 >= n := by
  have h2a : 2 * a n 1 = n * (n - 1) := by
    simpa [a_zero_right] using two_mul_a_one n
  -- `6 a1 = 3 n (n-1) >= 2 n`, hence `3 a1 >= n`.
  have h6 : 6 * a n 1 = 3 * n * (n - 1) := by
    calc
      6 * a n 1 = 3 * (2 * a n 1) := by ring
      _ = 3 * (n * (n - 1)) := by rw [h2a]
      _ = 3 * n * (n - 1) := by ac_rfl
  have hmul : 2 * n <= 3 * n * (n - 1) := by
    calc
      2 * n = n * 2 := by ac_rfl
      _ <= n * (3 * (n - 1)) := Nat.mul_le_mul_left n (by omega)
      _ = 3 * n * (n - 1) := by ac_rfl
  have h6n : 2 * n <= 6 * a n 1 := by rw [h6]; exact hmul
  have h2 : 2 * (3 * a n 1) = 6 * a n 1 := by ring
  rw [← h2] at h6n
  exact Nat.le_of_mul_le_mul_left h6n (by omega : 0 < 2)

/-- For `m >= 2`, `a_1 * a_{m-1} >= a_m`. -/
theorem a_one_mul_pred_ge (n m : Nat) (hm : 2 <= m) :
    a n 1 * a n (m - 1) >= a n m := by
  by_cases hsup : m <= n
  · have hn2 : 2 <= n := by omega
    have hrec : (m + 1) * a n m = (n - m) * a n (m - 1) :=
      a_succ_mul_eq (by omega)
    by_cases ha : a n (m - 1) = 0
    · have ham : a n m = 0 := by
        have : n < m := by
          have := (a_eq_zero_iff (n := n) (k := m - 1)).mp ha
          omega
        exact (a_eq_zero_iff (n := n) (k := m)).mpr (by omega)
      rw [ha, ham]; simp
    · have hcleared : n - m <= (m + 1) * a n 1 :=
        calc
          n - m <= n := Nat.sub_le _ _
          _ <= 3 * a n 1 := three_mul_a_one_ge n hn2
          _ <= (m + 1) * a n 1 := Nat.mul_le_mul_right _ (by omega)
      have hmul := Nat.mul_le_mul_right (a n (m - 1)) hcleared
      -- `(n-m) a(m-1) <= (m+1) a1 a(m-1)`
      -- LHS = `(m+1) a m`
      have : (m + 1) * a n m <= (m + 1) * (a n 1 * a n (m - 1)) := by
        calc
          (m + 1) * a n m = (n - m) * a n (m - 1) := hrec
          _ <= (m + 1) * a n 1 * a n (m - 1) := by
            simpa [Nat.mul_assoc] using hmul
          _ = (m + 1) * (a n 1 * a n (m - 1)) := by ac_rfl
      exact Nat.le_of_mul_le_mul_left this (by omega)
  · have h1 : a n (m - 1) = 0 := (a_eq_zero_iff).mpr (by omega)
    have h2 : a n m = 0 := (a_eq_zero_iff).mpr (by omega)
    rw [h1, h2]; simp

/-- `D_{1,1} >= 0`. -/
theorem partialSync_R_T_one_one {n : Nat} (hn : 2 <= n) :
    R n 1 * T n 1 + R n 1 * T n 1 >=
      R n 2 * prevCoeff (T n) 1 + prevCoeff (R n) 1 * T n 2 := by
  simp only [prevCoeff, T_zero, R_zero, T_one, R_one, T_two, Nat.mul_zero, Nat.zero_add]
  simp only [fCoeff_succ]
  -- `2*(3a1)*(3n^2) >= 3*(3n a1)` i.e. `9 a1 n <= 18 a1 n^2`.
  have h : 9 * n * a n 1 <= 18 * a n 1 * n ^ 2 := by
    have hmul := Nat.mul_le_mul_left (9 * a n 1 * n) (show 1 <= 2 * n by omega)
    calc
      9 * n * a n 1 = 9 * a n 1 * n * 1 := by ac_rfl
      _ <= 9 * a n 1 * n * (2 * n) := hmul
      _ = 18 * a n 1 * n ^ 2 := by ring
  calc
    3 * (3 * n * a n 1) = 9 * n * a n 1 := by ring
    _ <= 18 * a n 1 * n ^ 2 := h
    _ = (3 * a n 1) * (3 * n ^ 2) + (3 * a n 1) * (3 * n ^ 2) := by ring

/-- Partial synchronicity at layer `ell = 1` for `m >= 2`. -/
theorem partialSync_R_T_one_of_two_le {n m : Nat} (hn : 2 <= n) (hm : 2 <= m) :
    R n m * T n 1 + R n 1 * T n m >=
      R n (m + 1) * prevCoeff (T n) 1 + prevCoeff (R n) 1 * T n (m + 1) := by
  simp only [prevCoeff, T_zero, R_zero, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
  have hRm : R n m = U n m := R_eq_U_of_ne_zero (by omega)
  have hR1 : R n 1 = 3 * a n 1 := by simp [R_one]
  have hT1 : T n 1 = 3 * n ^ 2 := T_one n
  have hTm : T n m = V n m := T_eq_V_of_ne_one (by omega)
  have hTm1 : T n (m + 1) = V n (m + 1) := T_eq_V_of_ne_one (by omega)
  rw [hRm, hR1, hT1, hTm, hTm1]
  have hVm : V n m = U n (m - 1) + 3 * (n - 1) * fCoeff n (m - 1) := by
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm1]
    rw [V_succ_eq_U_add_endpoint]
  have hVm1 : V n (m + 1) = U n m + 3 * (n - 1) * fCoeff n m :=
    V_succ_eq_U_add_endpoint n m
  rw [hVm, hVm1]
  have hge : a n 1 * fCoeff n (m - 1) >= fCoeff n m := by
    rw [fCoeff_eq_a_of_one_le (by omega), fCoeff_eq_a_of_one_le (by omega)]
    exact a_one_mul_pred_ge n m hm
  have hmain :
      n ^ 2 * U n m + a n 1 * U n (m - 1) +
          3 * (n - 1) * (a n 1 * fCoeff n (m - 1)) >=
        U n m + 3 * (n - 1) * fCoeff n m := by
    have hnpos : 0 < n ^ 2 := by
      have : 0 < n := by omega
      simpa [pow_two] using Nat.mul_pos this this
    have hU : U n m <= n ^ 2 * U n m :=
      Nat.le_mul_of_pos_left _ hnpos
    have hF : 3 * (n - 1) * fCoeff n m <=
        3 * (n - 1) * (a n 1 * fCoeff n (m - 1)) :=
      Nat.mul_le_mul_left _ hge
    have hmid :
        n ^ 2 * U n m + 3 * (n - 1) * (a n 1 * fCoeff n (m - 1)) <=
          n ^ 2 * U n m + a n 1 * U n (m - 1) +
            3 * (n - 1) * (a n 1 * fCoeff n (m - 1)) := by
      have := Nat.le_add_right
        (n ^ 2 * U n m + 3 * (n - 1) * (a n 1 * fCoeff n (m - 1)))
        (a n 1 * U n (m - 1))
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
    exact Nat.le_trans (Nat.add_le_add hU hF) hmid
  have hexpanded :
      U n m * (3 * n ^ 2) +
          (3 * a n 1) * (U n (m - 1) + 3 * (n - 1) * fCoeff n (m - 1)) =
        3 * (n ^ 2 * U n m + a n 1 * U n (m - 1) +
          3 * (n - 1) * (a n 1 * fCoeff n (m - 1))) := by
    ring
  rw [hexpanded]
  exact Nat.mul_le_mul_left 3 hmain

theorem partialSync_R_T_one {n m : Nat} (hn : 2 <= n) (hm : 1 <= m) :
    R n m * T n 1 + R n 1 * T n m >=
      R n (m + 1) * prevCoeff (T n) 1 + prevCoeff (R n) 1 * T n (m + 1) := by
  cases m with
  | zero => omega
  | succ m =>
      cases m with
      | zero => exact partialSync_R_T_one_one hn
      | succ m => exact partialSync_R_T_one_of_two_le hn (by omega)

/-! ## Layer `ell = 2` -/

/--
Auxiliary comparison behind `beta_2 >= alpha_4`.  Cancelling the common factor `3n`
from `T_2 R_3 >= T_1 R_4` reduces it to `a_1 U_3 >= n U_4`.
-/
private theorem a_one_mul_U_three_ge {n : Nat} (hn : 3 <= n) :
    a n 1 * U n 3 >= n * U n 4 := by
  rw [U_three, U_four]
  simp only [fCoeff_succ]
  by_cases hn5 : 5 <= n
  · have hRat :
        ((n * (a n 1 * a n 3 + a n 2 * a n 2 + a n 3 * a n 1 + 3 * a n 4) : Nat) : Rat) <=
          ((a n 1 * (a n 1 * a n 2 + a n 2 * a n 1 + 3 * a n 3) : Nat) : Rat) := by
      push_cast
      rw [a_one_closed_rat (n := n) (by omega), a_two_closed_rat (n := n) (by omega),
        a_three_closed_rat (n := n) (by omega), a_four_closed_rat (n := n) hn5]
      have hnrat : (5 : Rat) <= n := by exact_mod_cast hn5
      have hcubic : 0 <=
          (10 : Rat) * n ^ 3 + 87 * n ^ 2 - 124 * n - 81 := by
        set t : Rat := (n : Rat) - 3
        have ht : 0 <= t := by linarith
        have hn' : (n : Rat) = t + 3 := by ring
        rw [hn']
        ring_nf
        nlinarith [sq_nonneg t, mul_self_nonneg t, ht]
      have hn2sq : (0 : Rat) <= (n : Rat) ^ 2 := by positivity
      have hn2m2 : (0 : Rat) <= (n : Rat) - 2 := by linarith
      have hn1 : (0 : Rat) <= (n : Rat) - 1 := by linarith
      have hfull :=
        mul_nonneg (mul_nonneg (mul_nonneg hn2sq hn2m2) hn1) hcubic
      field_simp
      nlinarith [hfull]
    exact_mod_cast hRat
  · interval_cases n <;> native_decide

/-- `beta_2 >= alpha_4`, i.e. `T_2 R_3 >= T_1 R_4`. -/
theorem T_two_R_three_ge_T_one_R_four {n : Nat} (hn : 3 <= n) :
    T n 2 * R n 3 >= T n 1 * R n 4 := by
  have hR3 : R n 3 = U n 3 := R_eq_U_of_ne_zero (by omega)
  have hR4 : R n 4 = U n 4 := R_eq_U_of_ne_zero (by omega)
  rw [hR3, hR4, T_two, T_one]
  simp only [fCoeff_succ]
  have hkey := a_one_mul_U_three_ge hn
  calc
    3 * n * a n 1 * U n 3 = 3 * n * (a n 1 * U n 3) := by ring
    _ >= 3 * n * (n * U n 4) := Nat.mul_le_mul_left (3 * n) hkey
    _ = 3 * n ^ 2 * U n 4 := by ring

/-- `alpha_2 >= beta_4`, i.e. `R_2 T_3 >= R_1 T_4`. -/
theorem R_two_T_three_ge_R_one_T_four {n : Nat} (hn : 3 <= n) :
    R n 2 * T n 3 >= R n 1 * T n 4 := by
  have hT3 : T n 3 = V n 3 := T_eq_V_of_ne_one (by omega)
  have hT4 : T n 4 = V n 4 := T_eq_V_of_ne_one (by omega)
  rw [hT3, hT4, R_one, R_two, V_three, V_four]
  simp only [fCoeff_succ]
  by_cases hn4 : 4 <= n
  · have hRat :
        (((3 * a n 1) * (a n 1 * a n 2 + a n 2 * a n 1 + 3 * n * a n 3) : Nat) : Rat) <=
          (((a n 1 * a n 1 + 3 * a n 2) * (a n 1 * a n 1 + 3 * n * a n 2) : Nat) : Rat) := by
      push_cast
      rw [a_one_closed_rat (n := n) (by omega), a_two_closed_rat (n := n) (by omega),
        a_three_closed_rat (n := n) hn4]
      have hnrat : (4 : Rat) <= n := by exact_mod_cast hn4
      have hcubic : 0 <= (3 : Rat) * n ^ 3 - 9 * n ^ 2 + 10 * n - 6 := by
        set t : Rat := (n : Rat) - 3
        have ht : 0 <= t := by linarith
        have hn' : (n : Rat) = t + 3 := by ring
        rw [hn']
        ring_nf
        nlinarith [sq_nonneg t, mul_self_nonneg t, ht]
      have hn3cube : (0 : Rat) <= (n : Rat) ^ 3 := by positivity
      have hn1sq : (0 : Rat) <= ((n : Rat) - 1) ^ 2 := sq_nonneg _
      have hfull := mul_nonneg (mul_nonneg hn3cube hn1sq) hcubic
      field_simp
      nlinarith [hfull]
    exact_mod_cast hRat
  · interval_cases n <;> native_decide

/-- `D_{2,2} >= 0`. -/
theorem partialSync_R_T_two_two {n : Nat} (hn : 2 <= n) :
    R n 2 * T n 2 + R n 2 * T n 2 >=
      R n 3 * prevCoeff (T n) 2 + prevCoeff (R n) 2 * T n 3 := by
  change R n 2 * T n 2 + R n 2 * T n 2 >= R n 3 * T n 1 + R n 1 * T n 3
  have hR3 : R n 3 = U n 3 := R_eq_U_of_ne_zero (by omega)
  have hT3 : T n 3 = V n 3 := T_eq_V_of_ne_one (by omega)
  rw [hR3, hT3, T_one, T_two, R_one, R_two, U_three, V_three]
  simp only [fCoeff_succ]
  by_cases hn4 : 4 <= n
  · have hRat :
        (((a n 1 * a n 2 + a n 2 * a n 1 + 3 * a n 3) * (3 * n ^ 2) +
            (3 * a n 1) * (a n 1 * a n 1 + 3 * n * a n 2) : Nat) : Rat) <=
          (((a n 1 * a n 1 + 3 * a n 2) * (3 * n * a n 1) +
              (a n 1 * a n 1 + 3 * a n 2) * (3 * n * a n 1) : Nat) : Rat) := by
      push_cast
      rw [a_one_closed_rat (n := n) (by omega), a_two_closed_rat (n := n) (by omega),
        a_three_closed_rat (n := n) hn4]
      have hnrat : (4 : Rat) <= n := by exact_mod_cast hn4
      have hcubic : 0 <= (2 : Rat) * n ^ 3 + n - 9 := by
        set t : Rat := (n : Rat) - 2
        have ht : 0 <= t := by linarith
        have hn' : (n : Rat) = t + 2 := by ring
        rw [hn']
        ring_nf
        nlinarith [sq_nonneg t, mul_self_nonneg t, ht]
      have hn3cube : (0 : Rat) <= (n : Rat) ^ 3 := by positivity
      have hn1 : (0 : Rat) <= (n : Rat) - 1 := by linarith
      have hfull := mul_nonneg (mul_nonneg hn3cube hn1) hcubic
      field_simp
      nlinarith [hfull]
    exact_mod_cast hRat
  · interval_cases n <;> native_decide

/--
For `3 <= m <= 2n-2`, the two endpoint ratio comparisons imply `D_{m,2} >= 0`.
-/
theorem partialSync_R_T_two_of_three_le {n m : Nat}
    (hn : 3 <= n) (hm : 3 <= m) (hmupper : m <= 2 * n - 2) :
    R n m * T n 2 + R n 2 * T n m >=
      R n (m + 1) * prevCoeff (T n) 2 + prevCoeff (R n) 2 * T n (m + 1) := by
  change R n m * T n 2 + R n 2 * T n m >= R n (m + 1) * T n 1 + R n 1 * T n (m + 1)
  have hn2 : 2 <= n := by omega
  have hRlc := logConcave_R hn2
  have hTlc := logConcave_T hn2
  have hTR := T_two_R_three_ge_T_one_R_four (n := n) (by omega)
  have hRT := R_two_T_three_ge_R_one_T_four (n := n) (by omega)
  -- `beta_2 >= alpha_4` and `alpha_4 >= alpha_(m+1)` propagate via `T`'s ratio monotonicity;
  -- `T`'s support extends one index past `R`'s, so no boundary case arises here.
  have hTpos : forall k, 3 <= k -> k <= m + 1 -> 0 < T n k := fun k hk1 hk2 =>
    (T_positive_iff hn2).mpr ⟨by omega, by omega⟩
  have hTratio : T n 4 * T n m >= T n 3 * T n (m + 1) :=
    logConcave_ratio_le (x := T n) hTlc (p := 3) (qEnd := m) hm hTpos
  have hT3pos : 0 < T n 3 := hTpos 3 (by omega) (by omega)
  have h2 : R n 2 * T n m >= R n 1 * T n (m + 1) := by
    have step1 : R n 2 * T n 3 * T n m >= R n 1 * T n 4 * T n m :=
      Nat.mul_le_mul_right (T n m) hRT
    have step2 : R n 1 * T n 4 * T n m >= R n 1 * T n 3 * T n (m + 1) := by
      have hh := Nat.mul_le_mul_left (R n 1) hTratio
      calc
        R n 1 * T n 4 * T n m = R n 1 * (T n 4 * T n m) := by ac_rfl
        _ >= R n 1 * (T n 3 * T n (m + 1)) := hh
        _ = R n 1 * T n 3 * T n (m + 1) := by ac_rfl
    have hchain : R n 2 * T n 3 * T n m >= R n 1 * T n 3 * T n (m + 1) :=
      Nat.le_trans step2 step1
    have hcomm : T n 3 * (R n 2 * T n m) >= T n 3 * (R n 1 * T n (m + 1)) := by
      calc
        T n 3 * (R n 2 * T n m) = R n 2 * T n 3 * T n m := by ac_rfl
        _ >= R n 1 * T n 3 * T n (m + 1) := hchain
        _ = T n 3 * (R n 1 * T n (m + 1)) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hcomm hT3pos
  -- `beta_2 >= alpha_4` and `alpha_4 >= alpha_(m+1)` propagate via `R`'s ratio monotonicity, but
  -- `R`'s support ends exactly at `2n-2`, so `R (m+1)` may vanish at `m = 2n-2`.
  have h1 : R n m * T n 2 >= R n (m + 1) * T n 1 := by
    by_cases hR0 : R n (m + 1) = 0
    · simp [hR0]
    · have hRpos1 : 0 < R n (m + 1) := Nat.pos_of_ne_zero hR0
      have hmle : m + 1 <= 2 * n - 2 := (R_positive_iff hn2).mp hRpos1
      have hRpos' : forall k, 3 <= k -> k <= m + 1 -> 0 < R n k := fun k hk1 hk2 =>
        (R_positive_iff hn2).mpr (by omega)
      have hRratio : R n 4 * R n m >= R n 3 * R n (m + 1) :=
        logConcave_ratio_le (x := R n) hRlc (p := 3) (qEnd := m) hm hRpos'
      have hR3pos : 0 < R n 3 := hRpos' 3 (by omega) (by omega)
      have step1 : T n 2 * R n 3 * R n m >= T n 1 * R n 4 * R n m :=
        Nat.mul_le_mul_right (R n m) hTR
      have step2 : T n 1 * R n 4 * R n m >= T n 1 * R n 3 * R n (m + 1) := by
        have hh := Nat.mul_le_mul_left (T n 1) hRratio
        calc
          T n 1 * R n 4 * R n m = T n 1 * (R n 4 * R n m) := by ac_rfl
          _ >= T n 1 * (R n 3 * R n (m + 1)) := hh
          _ = T n 1 * R n 3 * R n (m + 1) := by ac_rfl
      have hchain : T n 2 * R n 3 * R n m >= T n 1 * R n 3 * R n (m + 1) :=
        Nat.le_trans step2 step1
      have hcomm : R n 3 * (T n 2 * R n m) >= R n 3 * (T n 1 * R n (m + 1)) := by
        calc
          R n 3 * (T n 2 * R n m) = T n 2 * R n 3 * R n m := by ac_rfl
          _ >= T n 1 * R n 3 * R n (m + 1) := hchain
          _ = R n 3 * (T n 1 * R n (m + 1)) := by ac_rfl
      have hfinal := Nat.le_of_mul_le_mul_left hcomm hR3pos
      simpa [Nat.mul_comm] using hfinal
  exact Nat.add_le_add h1 h2

/-- Tail case `m = 2n-1`. -/
theorem partialSync_R_T_two_boundary {n : Nat} (hn : 2 <= n) :
    R n (2 * n - 1) * T n 2 + R n 2 * T n (2 * n - 1) >=
      R n (2 * n - 1 + 1) * prevCoeff (T n) 2 + prevCoeff (R n) 2 * T n (2 * n - 1 + 1) := by
  have heq : 2 * n - 1 + 1 = 2 * n := by omega
  rw [heq]
  have hR : R n (2 * n - 1) = 0 :=
    R_eq_zero_of_two_mul_sub_one_le (by omega) (by omega)
  have hR' : R n (2 * n) = 0 :=
    R_eq_zero_of_two_mul_sub_one_le (by omega) (by omega)
  have hT : T n (2 * n) = 0 := T_eq_zero_of_two_mul_le (by omega)
  simp [hR, hR', hT, prevCoeff]

/-- Far tail `m >= 2n`. -/
theorem partialSync_R_T_two_far_tail {n m : Nat} (hn : 2 <= n) (hm : 2 * n <= m) :
    R n m * T n 2 + R n 2 * T n m >=
      R n (m + 1) * prevCoeff (T n) 2 + prevCoeff (R n) 2 * T n (m + 1) := by
  have hRm : R n m = 0 :=
    R_eq_zero_of_two_mul_sub_one_le (by omega) (by omega)
  have hRm1 : R n (m + 1) = 0 :=
    R_eq_zero_of_two_mul_sub_one_le (by omega) (by omega)
  have hTm : T n m = 0 := T_eq_zero_of_two_mul_le hm
  have hTm1 : T n (m + 1) = 0 := T_eq_zero_of_two_mul_le (by omega)
  simp [hRm, hRm1, hTm, hTm1, prevCoeff]

/-- Partial synchronicity at layer `ell = 2` for `m >= 2`. -/
theorem partialSync_R_T_two {n m : Nat} (hn : 2 <= n) (hm : 2 <= m) :
    R n m * T n 2 + R n 2 * T n m >=
      R n (m + 1) * prevCoeff (T n) 2 + prevCoeff (R n) 2 * T n (m + 1) := by
  by_cases hm2 : m = 2
  · subst m; exact partialSync_R_T_two_two hn
  · by_cases hfar : 2 * n <= m
    · exact partialSync_R_T_two_far_tail hn hfar
    · by_cases hbd : m = 2 * n - 1
      · subst m; exact partialSync_R_T_two_boundary hn
      · have hm3 : 3 <= m := by omega
        have hmupper : m <= 2 * n - 2 := by omega
        have hn3 : 3 <= n := by omega
        exact partialSync_R_T_two_of_three_le hn3 hm3 hmupper

/-! ## Finite check for `n = 2` and the degenerate parameters `n = 0, 1` -/

private theorem partialSync_R_T_two_parameter_finite :
    forall m ell, ell <= m -> m <= 4 ->
      R 2 m * T 2 ell + R 2 ell * T 2 m >=
        R 2 (m + 1) * prevCoeff (T 2) ell + prevCoeff (R 2) ell * T 2 (m + 1) := by
  intro m ell hell hm
  interval_cases m <;> interval_cases ell <;> native_decide

theorem partiallySynchronized_R_T_two_parameter :
    PartiallySynchronized (R 2) (T 2) := by
  intro m ell hell
  by_cases hm : m <= 4
  · exact partialSync_R_T_two_parameter_finite m ell hell hm
  · have hRm : R 2 m = 0 := R_eq_zero_of_two_mul_sub_one_le (by omega) (by omega)
    have hRm1 : R 2 (m + 1) = 0 := R_eq_zero_of_two_mul_sub_one_le (by omega) (by omega)
    have hTm : T 2 m = 0 := T_eq_zero_of_two_mul_le (by omega)
    have hTm1 : T 2 (m + 1) = 0 := T_eq_zero_of_two_mul_le (by omega)
    simp [hRm, hRm1, hTm, hTm1]

/-- Degenerate parameter `n = 0`: `T 0` vanishes identically. -/
theorem partiallySynchronized_R_T_zero_parameter :
    PartiallySynchronized (R 0) (T 0) := by
  intro m ell _hell
  have hT : forall k, T 0 k = 0 := fun k => T_eq_zero_of_two_mul_le (by omega)
  have hR : R 0 (m + 1) = 0 :=
    R_eq_zero_of_two_mul_sub_one_le (by omega) (by omega)
  simp [hT, hR]

/--
Degenerate parameter `n = 1`: `R 1` is supported only at `0` and `T 1` only at
`1`, so the only nontrivial layer is `ell = 1`.
-/
theorem partiallySynchronized_R_T_one_parameter :
    PartiallySynchronized (R 1) (T 1) := by
  intro m ell hell
  have hR1 : R 1 (m + 1) = 0 :=
    R_eq_zero_of_two_mul_sub_one_le (by omega) (by omega)
  by_cases hell1 : ell = 1
  · subst hell1
    have hm1 : 1 <= m := hell
    have hRm : R 1 m = 0 :=
      R_eq_zero_of_two_mul_sub_one_le (by omega) (by omega)
    have hTm1 : T 1 (m + 1) = 0 := T_eq_zero_of_two_mul_le (by omega)
    simp [hR1, hRm, hTm1]
  · have hprev0 : prevCoeff (R 1) ell = 0 := by
      cases ell with
      | zero => simp [prevCoeff]
      | succ k =>
          have hk0 : k ≠ 0 := by omega
          have hRk : R 1 k = 0 := R_eq_zero_of_two_mul_sub_one_le hk0 (by omega)
          simpa [prevCoeff] using hRk
    simp [hR1, hprev0]

/-- Global endpoint-atom stability: `R ~_p T`. -/
theorem partiallySynchronized_R_T (n : Nat) :
    PartiallySynchronized (R n) (T n) := by
  intro m ell hell
  by_cases hn : 2 <= n
  · match ell with
    | 0 => exact partialSync_R_T_zero n m
    | 1 => exact partialSync_R_T_one hn hell
    | 2 => exact partialSync_R_T_two hn hell
    | ell + 3 => exact partialSync_R_T_of_three_le hn (by omega) hell
  · interval_cases n
    · exact partiallySynchronized_R_T_zero_parameter m ell hell
    · exact partiallySynchronized_R_T_one_parameter m ell hell

end ThetaNNNOne
