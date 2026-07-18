import ThetaNNNOne.MixedTerm
import Mathlib.Tactic.Ring

/-!
# Pure gaps: `LogConcave (A n)` and `LogConcave (B n)`

Lemma (pure gaps) from `main.tex`: for every `n`, both coefficient sequences
`A n` and `B n` are log-concave.

The proof follows the manuscript route. Away from their forced boundary
values (`A n 0 = 1` and `B n 1 = n^3`), `A n` and `B n` are `f`-convolutions
`fR n = fCoeff n * R n` and `fT n = fCoeff n * T n` of the already
log-concave, no-internal-zero kernels `R n` and `T n` (`EndpointAtoms.lean`)
with the log-concave, no-internal-zero kernel `fCoeff n`
(`logConcave_fCoeff`, `fCoeff_noInternalZeros`).

The key extra ingredient (not needed for the mixed-term cross inequality) is
that a log-concave, no-internal-zero sequence `x` is automatically partially
synchronized with itself (`partiallySynchronized_self`); feeding this into
the diagonal convolution-closure theorem (`ConvolutionClosure.lean`) gives
the pure gap of the convolution `z * x` for a log-concave, no-internal-zero
kernel `z`.  This handles every index away from the two forced boundary
atoms; the two boundary gaps (`A` at degree `1`, `B` at degree `2`) are
elementary Pascal-triangle computations, and the degenerate parameters
`n <= 1` (where `f` vanishes identically) are handled directly.
-/

namespace ThetaNNNOne

/-! ## A sequence that is log-concave and has no internal zeros is
self-partially-synchronized -/

/--
For a log-concave, no-internal-zero sequence `x`, the pair `(x, x)` is
partially synchronized.  This is the degenerate diagonal case of the
Hu-Wang-Zhao-Zhao synchronization machinery: for `x = y`, both cross
conditions in `Synchronized` collapse to plain log-concavity, and the
off-diagonal propagation lemma from `PartialSynchronization.lean` supplies
the rest.
-/
theorem partiallySynchronized_self {x : Nat -> Nat} (hx : LogConcave x)
    (hxnoz : NoInternalZeros x) : PartiallySynchronized x x := by
  have hcross : forall k, SecondSyncCross x x k := by
    intro k
    have h := hx k
    unfold SecondSyncCross
    rw [Nat.mul_comm (x (k + 1)) (prevCoeff x k)]
    exact h
  intro m l hlm
  cases l with
  | zero =>
      have hz : x (m + 1) * prevCoeff x 0 + prevCoeff x 0 * x (m + 1) = 0 := by
        simp [prevCoeff]
      rw [hz]
      exact Nat.zero_le _
  | succ l =>
      show x m * x (l + 1) + x (l + 1) * x m >=
        x (m + 1) * prevCoeff x (l + 1) + prevCoeff x (l + 1) * x (m + 1)
      rw [show prevCoeff x (l + 1) = x l from rfl]
      by_cases hxl : 0 < x (l + 1)
      · have hcore := sync_offDiagonal_second_of_pos hx hcross hxnoz
          (n := l + 1) (t := m) (by omega) hlm hxl
        have hcore' : x m * x (l + 1) >= x (m + 1) * x l := by
          have hidx : (l + 1) - 1 = l := by omega
          rwa [hidx] at hcore
        have hcomm1 : x (l + 1) * x m = x m * x (l + 1) := Nat.mul_comm _ _
        have hcomm2 : x l * x (m + 1) = x (m + 1) * x l := Nat.mul_comm _ _
        rw [hcomm1, hcomm2]
        omega
      · have hxl0 : x (l + 1) = 0 := Nat.eq_zero_of_not_pos hxl
        by_cases hxlpred : x l = 0
        · simp [hxl0, hxlpred]
        · have hxlpos : 0 < x l := Nat.pos_of_ne_zero hxlpred
          have hxm1 : x (m + 1) = 0 := by
            by_contra hne
            have hpos := Nat.pos_of_ne_zero hne
            have hbad := hxnoz l (l + 1) (m + 1) (by omega) (by omega) hxlpos hpos
            omega
          simp [hxl0, hxm1]

/-! ## Pure gap of a convolution against a self-synchronized kernel -/

/--
If `x` is log-concave with no internal zeros and `z` is a log-concave,
no-internal-zero kernel, the convolution `z * x` (as `coefficientConvolution
z x`) is itself log-concave: the diagonal case of the convolution-closure
theorem, applied to the self-synchronized pair `(x, x)`.
-/
theorem coefficientConvolution_self_pure_gap
    {x : Nat -> Nat} (hx : LogConcave x) (hxnoz : NoInternalZeros x)
    {z : Nat -> Nat} (hz : LogConcave z) (hznoz : NoInternalZeros z)
    {d : Nat} (hd : 1 <= d) :
    coefficientConvolution z x d * coefficientConvolution z x d >=
      coefficientConvolution z x (d - 1) * coefficientConvolution z x (d + 1) := by
  have hself : PartiallySynchronized x x := partiallySynchronized_self hx hxnoz
  have hkey := partiallySynchronized_convolution_diagonal hself hz hznoz hd
  have heq1 : 2 * coefficientConvolution z x d * coefficientConvolution z x d =
      2 * (coefficientConvolution z x d * coefficientConvolution z x d) := by ring
  have heq2 : coefficientConvolution z x (d + 1) * coefficientConvolution z x (d - 1) +
      coefficientConvolution z x (d - 1) * coefficientConvolution z x (d + 1) =
      2 * (coefficientConvolution z x (d - 1) * coefficientConvolution z x (d + 1)) := by
    ring
  rw [heq1, heq2] at hkey
  omega

theorem fR_pure_gap {n d : Nat} (hn : 2 <= n) (hd : 1 <= d) :
    fR n d * fR n d >= fR n (d - 1) * fR n (d + 1) := by
  unfold fR
  exact coefficientConvolution_self_pure_gap (logConcave_R hn) (R_noInternalZeros hn)
    (logConcave_fCoeff n) (fCoeff_noInternalZeros hn) hd

theorem fT_pure_gap {n d : Nat} (hn : 2 <= n) (hd : 1 <= d) :
    fT n d * fT n d >= fT n (d - 1) * fT n (d + 1) := by
  unfold fT
  exact coefficientConvolution_self_pure_gap (logConcave_T hn) (T_noInternalZeros hn)
    (logConcave_fCoeff n) (fCoeff_noInternalZeros hn) hd

/-! ## The degenerate parameters `n <= 1`: `f` vanishes identically -/

private theorem fCoeff_le_one_eq_zero {n : Nat} (hn : n <= 1) (k : Nat) :
    fCoeff n k = 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · by_cases hn0 : n = 0
    · subst hn0
      exact fCoeff_eq_zero_of_lt (by omega)
    · have hn1 : n = 1 := by omega
      subst hn1
      exact fCoeff_one_eq_zero k

private theorem coefficientConvolution_fCoeff_le_one_eq_zero {n : Nat} (hn : n <= 1)
    (y : Nat -> Nat) (k : Nat) :
    coefficientConvolution (fCoeff n) y k = 0 := by
  rw [coefficientConvolution_eq_finset_sum]
  apply Finset.sum_eq_zero
  intro i _
  simp [fCoeff_le_one_eq_zero hn]

/-- For `n <= 1`, `A n` vanishes away from its forced constant term. -/
theorem A_le_one_eq_zero_of_ne_zero {n k : Nat} (hn : n <= 1) (hk : k ≠ 0) :
    A n k = 0 := by
  rw [A_eq_fR_of_ne_zero hk]
  unfold fR
  exact coefficientConvolution_fCoeff_le_one_eq_zero hn (R n) k

/-- For `n <= 1`, `B n` vanishes away from its forced linear term (degree `1`). -/
theorem B_le_one_eq_zero_of_two_le {n k : Nat} (hn : n <= 1) (hk : 2 <= k) :
    B n k = 0 := by
  rw [B_eq_fT_of_two_le hk]
  unfold fT
  exact coefficientConvolution_fCoeff_le_one_eq_zero hn (T n) k

/-! ## The boundary bump `2 * a_1^2 >= a_2` (Pascal-triangle computation) -/

/-- Cleared-denominator comparison: `n * a_2 <= 2 * a_1^2`, for every `n`. -/
private theorem n_mul_a_two_le_two_mul_a_one_sq (n : Nat) :
    n * a n 2 <= 2 * (a n 1 * a n 1) := by
  have hstep : n - 2 <= 3 * (n - 1) := by omega
  have h1 : n * (n - 2) <= n * (3 * (n - 1)) := Nat.mul_le_mul_left n hstep
  have h2 : n * (n - 1) = 2 * a n 1 := by rw [two_mul_a_one n, a_zero_right]
  have h3 : n * (3 * (n - 1)) = 6 * a n 1 := by
    rw [show n * (3 * (n - 1)) = 3 * (n * (n - 1)) by ring, h2]
    ring
  rw [h3] at h1
  have h4 : n * (n - 2) * a n 1 <= 6 * a n 1 * a n 1 := Nat.mul_le_mul_right (a n 1) h1
  have h5 : a n 1 * (n - 2) = 3 * a n 2 := (three_mul_a_two n).symm
  have h6 : n * (n - 2) * a n 1 = 3 * (n * a n 2) := by
    rw [show n * (n - 2) * a n 1 = n * (a n 1 * (n - 2)) by ring, h5]
    ring
  rw [h6] at h4
  have h7 : 6 * a n 1 * a n 1 = 3 * (2 * (a n 1 * a n 1)) := by ring
  rw [h7] at h4
  exact Nat.le_of_mul_le_mul_left h4 (by omega)

/-- The first pure-gap comparison of the row `1, binom(n,2), binom(n,3), ...`. -/
private theorem a_two_le_two_mul_a_one_sq (n : Nat) :
    a n 2 <= 2 * (a n 1 * a n 1) := by
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have h1 : a 0 1 = 0 := by simp [a, Nat.choose_zero_succ]
    have h2 : a 0 2 = 0 := by simp [a, Nat.choose_zero_succ]
    rw [h1, h2]
  · have hle : 1 * a n 2 <= n * a n 2 := Nat.mul_le_mul_right (a n 2) (by omega)
    have hle' : a n 2 <= n * a n 2 := by simpa using hle
    exact Nat.le_trans hle' (n_mul_a_two_le_two_mul_a_one_sq n)

/-! ## Boundary pure gaps for `A` (degree `1`) and `B` (degree `2`) -/

theorem pure_gap_A_one (n : Nat) :
    A n 1 * A n 1 >= prevCoeff (A n) 1 * A n 2 := by
  have hprev : prevCoeff (A n) 1 = A n 0 := rfl
  rw [hprev, A_zero, A_one, A_two]
  have hf1 : fCoeff n 1 = a n 1 := fCoeff_eq_a_of_one_le (by omega)
  have hf2 : fCoeff n 2 = a n 2 := fCoeff_eq_a_of_one_le (by omega)
  rw [hf1, hf2]
  have hgoal1 := a_two_le_two_mul_a_one_sq n
  have heqL : 3 * a n 1 * (3 * a n 1) =
      3 * (a n 1 * a n 1) + 6 * (a n 1 * a n 1) := by ring
  have heqR : 1 * (3 * a n 1 * a n 1 + 3 * a n 2) =
      3 * (a n 1 * a n 1) + 3 * a n 2 := by ring
  rw [heqL, heqR]
  have hle : 3 * a n 2 <= 6 * (a n 1 * a n 1) := by
    calc 3 * a n 2 <= 3 * (2 * (a n 1 * a n 1)) := Nat.mul_le_mul_left 3 hgoal1
      _ = 6 * (a n 1 * a n 1) := by ring
  exact Nat.add_le_add_left hle _

theorem pure_gap_B_two (n : Nat) :
    B n 2 * B n 2 >= prevCoeff (B n) 2 * B n 3 := by
  have hprev : prevCoeff (B n) 2 = B n 1 := rfl
  rw [hprev, B_one, B_two, B_three]
  have hf1 : fCoeff n 1 = a n 1 := fCoeff_eq_a_of_one_le (by omega)
  have hf2 : fCoeff n 2 = a n 2 := fCoeff_eq_a_of_one_le (by omega)
  rw [hf1, hf2]
  have hgoal2 := n_mul_a_two_le_two_mul_a_one_sq n
  have hkey : 3 * n ^ 5 * a n 2 <= 6 * n ^ 4 * (a n 1 * a n 1) := by
    have hscaled := Nat.mul_le_mul_left (3 * n ^ 4) hgoal2
    calc 3 * n ^ 5 * a n 2 = 3 * n ^ 4 * (n * a n 2) := by ring
      _ <= 3 * n ^ 4 * (2 * (a n 1 * a n 1)) := hscaled
      _ = 6 * n ^ 4 * (a n 1 * a n 1) := by ring
  have hLeq : 3 * n ^ 2 * a n 1 * (3 * n ^ 2 * a n 1) =
      3 * n ^ 4 * (a n 1 * a n 1) + 6 * n ^ 4 * (a n 1 * a n 1) := by ring
  have hReq : n ^ 3 * (a n 1 * (3 * n * a n 1) + a n 2 * (3 * n ^ 2)) =
      3 * n ^ 4 * (a n 1 * a n 1) + 3 * n ^ 5 * a n 2 := by ring
  rw [hLeq, hReq]
  exact Nat.add_le_add_left hkey _

/-! ## Assembling the pure gaps for `A` and `B` -/

theorem pure_gap_A (n d : Nat) :
    A n d * A n d >= prevCoeff (A n) d * A n (d + 1) := by
  match d with
  | 0 => simp [prevCoeff]
  | 1 => exact pure_gap_A_one n
  | d + 2 =>
      by_cases hn : 2 <= n
      · have hd1 : 1 <= d + 2 := by omega
        have hgap := fR_pure_gap hn hd1
        have hidx : d + 2 - 1 = d + 1 := by omega
        rw [hidx] at hgap
        have hA0 : A n (d + 2) = fR n (d + 2) := A_eq_fR_of_ne_zero (by omega)
        have hA1 : A n (d + 1) = fR n (d + 1) := A_eq_fR_of_ne_zero (by omega)
        have hA2 : A n (d + 2 + 1) = fR n (d + 2 + 1) := A_eq_fR_of_ne_zero (by omega)
        show A n (d + 2) * A n (d + 2) >= A n (d + 1) * A n (d + 2 + 1)
        rw [hA0, hA1, hA2]
        exact hgap
      · have hn1 : n <= 1 := by omega
        have hA1 : A n (d + 2) = 0 := A_le_one_eq_zero_of_ne_zero hn1 (by omega)
        have hA2 : A n (d + 2 + 1) = 0 := A_le_one_eq_zero_of_ne_zero hn1 (by omega)
        rw [hA1, hA2]
        simp

theorem pure_gap_B (n d : Nat) :
    B n d * B n d >= prevCoeff (B n) d * B n (d + 1) := by
  match d with
  | 0 => simp [prevCoeff]
  | 1 => simp [prevCoeff, B_zero]
  | 2 => exact pure_gap_B_two n
  | d + 3 =>
      by_cases hn : 2 <= n
      · have hd1 : 1 <= d + 3 := by omega
        have hgap := fT_pure_gap hn hd1
        have hidx : d + 3 - 1 = d + 2 := by omega
        rw [hidx] at hgap
        have hB0 : B n (d + 3) = fT n (d + 3) := B_eq_fT_of_two_le (by omega)
        have hB1 : B n (d + 2) = fT n (d + 2) := B_eq_fT_of_two_le (by omega)
        have hB2 : B n (d + 3 + 1) = fT n (d + 3 + 1) := B_eq_fT_of_two_le (by omega)
        show B n (d + 3) * B n (d + 3) >= B n (d + 2) * B n (d + 3 + 1)
        rw [hB0, hB1, hB2]
        exact hgap
      · have hn1 : n <= 1 := by omega
        have hB1 : B n (d + 3) = 0 := B_le_one_eq_zero_of_two_le hn1 (by omega)
        have hB2 : B n (d + 3 + 1) = 0 := B_le_one_eq_zero_of_two_le hn1 (by omega)
        rw [hB1, hB2]
        simp

/-- Lemma (pure gaps), `A` half: `A n` is log-concave for every `n`. -/
theorem logConcave_A (n : Nat) : LogConcave (A n) := fun d => pure_gap_A n d

/-- Lemma (pure gaps), `B` half: `B n` is log-concave for every `n`. -/
theorem logConcave_B (n : Nat) : LogConcave (B n) := fun d => pure_gap_B n d

end ThetaNNNOne
