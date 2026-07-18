import ThetaNNNOne.PureGaps
import Mathlib.Tactic.Ring

/-!
# Log-concavity of the defect coefficient `h = A + B`

This file assembles the pure gaps of `A` and `B` (`PureGaps.lean`) with the
mixed-term cross inequality `cross_nonneg` (`MixedTerm.lean`) into the
log-concavity of the total defect coefficient `hCoeff = A + B`, for every
degree `d >= 3`:

```
(A + B)_d^2 - prev(A + B)_d * (A + B)_{d+1}
  = (A_d^2 - prevA_d * A_{d+1}) + (B_d^2 - prevB_d * B_{d+1})
    + (2 A_d B_d - prevA_d * B_{d+1} - prevB_d * A_{d+1})
```

with each of the three summands nonnegative: the first two are the pure gaps
of `A` and `B`, and the third is (twice) the mixed-term cross inequality.
-/

namespace ThetaNNNOne

/-- For `d >= 1`, `prevCoeff x d` is literally `x (d - 1)`. -/
theorem prevCoeff_eq_pred {x : Nat -> Nat} {d : Nat} (hd : 1 <= d) :
    prevCoeff x d = x (d - 1) := by
  have hd' : d = (d - 1) + 1 := by omega
  rw [hd']
  rfl

/--
Lemma (pure gaps) assembled with the mixed-term cross inequality: the defect
coefficient `hCoeff n = A n + B n` is log-concave at every degree `d >= 3`,
for every `n`.
-/
theorem logConcave_hCoeff_of_three_le {n d : Nat} (hd : 3 <= d) :
    hCoeff n d * hCoeff n d >= prevCoeff (hCoeff n) d * hCoeff n (d + 1) := by
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have hA : A 0 d = 0 := A_le_one_eq_zero_of_ne_zero (by omega) (by omega)
    have hB : B 0 d = 0 := B_le_one_eq_zero_of_two_le (by omega) (by omega)
    have hAsucc : A 0 (d + 1) = 0 := A_le_one_eq_zero_of_ne_zero (by omega) (by omega)
    have hBsucc : B 0 (d + 1) = 0 := B_le_one_eq_zero_of_two_le (by omega) (by omega)
    have hz : hCoeff 0 d = 0 := by simp [hCoeff, hA, hB]
    have hzsucc : hCoeff 0 (d + 1) = 0 := by simp [hCoeff, hAsucc, hBsucc]
    rw [hz, hzsucc]
    simp
  · have hn1 : 1 <= n := hnpos
    have hgapA := pure_gap_A n d
    have hgapB := pure_gap_B n d
    have hcross := cross_nonneg hn1 hd
    have hd1 : 1 <= d := by omega
    have hpA : prevCoeff (A n) d = A n (d - 1) := prevCoeff_eq_pred hd1
    have hpB : prevCoeff (B n) d = B n (d - 1) := prevCoeff_eq_pred hd1
    have hpH : prevCoeff (hCoeff n) d = A n (d - 1) + B n (d - 1) := by
      have hstep : prevCoeff (hCoeff n) d = hCoeff n (d - 1) := prevCoeff_eq_pred hd1
      rw [hstep]
      rfl
    rw [hpA] at hgapA
    rw [hpB] at hgapB
    show (A n d + B n d) * (A n d + B n d) >=
      prevCoeff (hCoeff n) d * (A n (d + 1) + B n (d + 1))
    rw [hpH]
    nlinarith [hgapA, hgapB, hcross]

end ThetaNNNOne
