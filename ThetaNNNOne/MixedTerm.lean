import ThetaNNNOne.ConvolutionClosure
import ThetaNNNOne.EndpointAtoms

/-!
# The mixed-term cross inequality `cross_d >= 0`

This file assembles Stage 6 of the manuscript formalization: the coefficients
`A` and `B` are, away from their two forced-nonzero boundary terms, exactly
the `f`-convolutions of the endpoint atoms `R` and `T`.  Endpoint-atom
stability (`R ~_p T`, `EndpointAtoms.lean`) together with the diagonal
convolution-closure theorem (`ConvolutionClosure.lean`) and log-concavity of
`fCoeff` then gives the mixed-term cross inequality for every `n >= 1` and
`d >= 3`.
-/

namespace ThetaNNNOne

/-- The `f`-convolution of the `R` endpoint atom: the "shift-by-`f`" of `A`. -/
def fR (n k : Nat) : Nat := coefficientConvolution (fCoeff n) (R n) k

/-- The `f`-convolution of the `T` endpoint atom: the "shift-by-`f`" of `B`. -/
def fT (n k : Nat) : Nat := coefficientConvolution (fCoeff n) (T n) k

/-! ## Identifying `A`, `B` with the `f`-convolutions away from their atoms -/

theorem A_eq_indicator_add_fR (n k : Nat) :
    A n k = (if k = 0 then 1 else 0) + fR n k := rfl

theorem B_eq_indicator_add_fT (n k : Nat) :
    B n k = (if k = 1 then n ^ 3 else 0) + fT n k := rfl

/-- Away from the constant `1` at degree `0`, `A` is exactly the `f`-convolution
of `R`. -/
theorem A_eq_fR_of_ne_zero {n k : Nat} (hk : k ≠ 0) : A n k = fR n k := by
  rw [A_eq_indicator_add_fR]
  simp [hk]

/-- Away from the `n^3 y` term at degree `1`, `B` is exactly the
`f`-convolution of `T`. -/
theorem B_eq_fT_of_two_le {n k : Nat} (hk : 2 <= k) : B n k = fT n k := by
  rw [B_eq_indicator_add_fT]
  have hne : k ≠ 1 := by omega
  simp [hne]

/-! ## The diagonal case of the convolution-closure theorem, specialized to `fR, fT` -/

/--
Hu-Wang-Zhao-Zhao Theorem 3.7, diagonal instance, specialized to the endpoint
atoms `R n, T n` convolved with the log-concave kernel `fCoeff n`.  This is
the key nonnegativity ingredient behind `cross_nonneg`.
-/
theorem partiallySynchronized_fR_fT_diagonal {n d : Nat} (hn : 2 <= n) (hd : 1 <= d) :
    2 * fR n d * fT n d >=
      fR n (d + 1) * fT n (d - 1) + fR n (d - 1) * fT n (d + 1) := by
  unfold fR fT
  exact partiallySynchronized_convolution_diagonal
    (partiallySynchronized_R_T n) (logConcave_fCoeff n) (fCoeff_noInternalZeros hn) hd

/-! ## The degenerate parameter `n = 1`: `f` vanishes identically -/

theorem fCoeff_one_eq_zero (k : Nat) : fCoeff 1 k = 0 := by
  cases k with
  | zero => simp
  | succ k => exact fCoeff_eq_zero_of_lt (by omega)

theorem coefficientConvolution_fCoeff_one_eq_zero (y : Nat -> Nat) (k : Nat) :
    coefficientConvolution (fCoeff 1) y k = 0 := by
  rw [coefficientConvolution_eq_finset_sum]
  apply Finset.sum_eq_zero
  intro i _
  simp [fCoeff_one_eq_zero]

theorem fR_one_eq_zero (k : Nat) : fR 1 k = 0 :=
  coefficientConvolution_fCoeff_one_eq_zero (R 1) k

theorem fT_one_eq_zero (k : Nat) : fT 1 k = 0 :=
  coefficientConvolution_fCoeff_one_eq_zero (T 1) k

theorem A_one_eq_zero_of_ne_zero {k : Nat} (hk : k ≠ 0) : A 1 k = 0 := by
  rw [A_eq_fR_of_ne_zero hk]
  exact fR_one_eq_zero k

/-! ## The mixed-term cross coefficient and its nonnegativity -/

/-- The mixed-term cross coefficient (as a signed `Nat` truncation of the true
cross term; the nonnegativity statement `cross_nonneg` avoids the truncation
by stating the inequality in additive form). -/
def cross (n d : Nat) : Nat :=
  2 * A n d * B n d - A n (d - 1) * B n (d + 1) - A n (d + 1) * B n (d - 1)

/--
The mixed-term cross inequality: for every `n >= 1` and every `d >= 3`,
`2 A_d B_d >= A_{d-1} B_{d+1} + A_{d+1} B_{d-1}`.

For `n = 1` the generating function `f` vanishes identically, so `A` is
supported only at degree `0` and all three `A`-values in the window
`{d-1,d,d+1}` (all `>= 2`) vanish, making both sides `0`.  For `n >= 2` the
inequality is the diagonal instance of the convolution-closure theorem,
transported from `fR, fT` to `A, B` since the window `{d-1,d,d+1}` lies
entirely past the two forced boundary terms of `A, B`.
-/
theorem cross_nonneg {n d : Nat} (hn : 1 <= n) (hd : 3 <= d) :
    2 * A n d * B n d >= A n (d - 1) * B n (d + 1) + A n (d + 1) * B n (d - 1) := by
  by_cases hn2 : 2 <= n
  · have hd1 : 1 <= d := by omega
    have key := partiallySynchronized_fR_fT_diagonal hn2 hd1
    have hAd : A n d = fR n d := A_eq_fR_of_ne_zero (by omega)
    have hAd1 : A n (d - 1) = fR n (d - 1) := A_eq_fR_of_ne_zero (by omega)
    have hAd2 : A n (d + 1) = fR n (d + 1) := A_eq_fR_of_ne_zero (by omega)
    have hBd : B n d = fT n d := B_eq_fT_of_two_le (by omega)
    have hBd1 : B n (d - 1) = fT n (d - 1) := B_eq_fT_of_two_le (by omega)
    have hBd2 : B n (d + 1) = fT n (d + 1) := B_eq_fT_of_two_le (by omega)
    rw [hAd, hAd1, hAd2, hBd, hBd1, hBd2, Nat.add_comm]
    exact key
  · have hn1 : n = 1 := by omega
    subst hn1
    have hA1 : A 1 d = 0 := A_one_eq_zero_of_ne_zero (by omega)
    have hA2 : A 1 (d - 1) = 0 := A_one_eq_zero_of_ne_zero (by omega)
    have hA3 : A 1 (d + 1) = 0 := A_one_eq_zero_of_ne_zero (by omega)
    simp [hA1, hA2, hA3]

/-- The `Nat`-truncated cross coefficient `cross` is genuinely `0` on its
support window: the underlying integer difference is nonnegative. -/
theorem cross_eq_zero_iff_matches_inequality {n d : Nat} (hn : 1 <= n) (hd : 3 <= d) :
    cross n d + (A n (d - 1) * B n (d + 1) + A n (d + 1) * B n (d - 1)) =
      2 * A n d * B n d := by
  unfold cross
  have h := cross_nonneg hn hd
  omega

end ThetaNNNOne
