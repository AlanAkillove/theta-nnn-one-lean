import ThetaNNNOne.DefectOne
import ThetaNNNOne.DefectTwo
import ThetaNNNOne.CoefficientLogConcavity

/-!
# Exact coefficient-level log-concavity classification

This file packages the coefficient model of Theorem (Exact log-concavity
classification) in `main.tex`: for every `n >= 1` and every defect `d >= 1`,

```
h_d(N_n)^2 >= h_{d-1}(N_n) h_{d+1}(N_n)
```

holds with the sole exception of `d = 2` when `n >= 26`.

The Whitney-number / graphic-matroid layer is intentionally out of scope
here; it will identify `W_i(M_n) = h_{r-i}(N_n)` with `r = 3n-2`.
-/

namespace ThetaNNNOne

/-! ## Low-index wrappers -/

theorem logConcave_hCoeff_zero (n : Nat) :
    hCoeff n 0 * hCoeff n 0 >= prevCoeff (hCoeff n) 0 * hCoeff n 1 := by
  simp [prevCoeff]

theorem logConcave_hCoeff_two_of_le_twenty_five {n : Nat}
    (hn : 1 <= n) (hupper : n <= 25) :
    hCoeff n 2 * hCoeff n 2 >= prevCoeff (hCoeff n) 2 * hCoeff n 3 := by
  have hprev : prevCoeff (hCoeff n) 2 = hCoeff n 1 := rfl
  rw [hprev]
  exact (defect_two_nonneg_iff hn).mpr hupper

theorem logConcave_hCoeff_two_fails_of_twenty_six_le {n : Nat}
    (hn : 26 <= n) :
    ¬ (hCoeff n 2 * hCoeff n 2 >= prevCoeff (hCoeff n) 2 * hCoeff n 3) := by
  have hprev : prevCoeff (hCoeff n) 2 = hCoeff n 1 := rfl
  rw [hprev]
  have hn1 : 1 <= n := by omega
  intro hge
  have : n <= 25 := (defect_two_nonneg_iff hn1).mp hge
  omega

/-! ## The classification -/

/--
Coefficient form of the manuscript's exact log-concavity classification:
for `n >= 1` and `d >= 1`, the defect inequality holds except precisely when
`d = 2` and `n >= 26`.
-/
theorem hCoeff_logConcave_classified {n d : Nat}
    (hn : 1 <= n) (hd : 1 <= d) :
    (hCoeff n d * hCoeff n d >= prevCoeff (hCoeff n) d * hCoeff n (d + 1)) ↔
      ¬ (d = 2 ∧ 26 <= n) := by
  constructor
  · intro hge hbad
    rcases hbad with ⟨hd2, hn26⟩
    subst hd2
    exact logConcave_hCoeff_two_fails_of_twenty_six_le hn26 hge
  · intro hok
    match d with
    | 0 => omega
    | 1 => exact logConcave_hCoeff_one n
    | 2 =>
        have hupper : n <= 25 := by
          by_contra hgt
          exact hok ⟨rfl, by omega⟩
        exact logConcave_hCoeff_two_of_le_twenty_five hn hupper
    | d + 3 =>
        exact logConcave_hCoeff_of_three_le (n := n) (d := d + 3) (by omega)

/-- Direct nonnegativity form: the inequality holds whenever the exceptional
pair `(d, n) = (2, ≥26)` is avoided. -/
theorem hCoeff_logConcave_of_not_exception {n d : Nat}
    (hn : 1 <= n) (hd : 1 <= d)
    (hok : ¬ (d = 2 ∧ 26 <= n)) :
    hCoeff n d * hCoeff n d >= prevCoeff (hCoeff n) d * hCoeff n (d + 1) :=
  (hCoeff_logConcave_classified hn hd).mpr hok

/-- For `n <= 25`, the full defect sequence is log-concave at every positive
index. -/
theorem logConcave_hCoeff_of_le_twenty_five {n : Nat}
    (hn : 1 <= n) (hupper : n <= 25) :
    forall d, 1 <= d ->
      hCoeff n d * hCoeff n d >= prevCoeff (hCoeff n) d * hCoeff n (d + 1) := by
  intro d hd
  exact hCoeff_logConcave_of_not_exception hn hd (by omega)

/-- For `n >= 26`, every positive defect other than `d = 2` is log-concave. -/
theorem logConcave_hCoeff_away_from_two {n d : Nat}
    (hn : 26 <= n) (hd : 1 <= d) (hd2 : d ≠ 2) :
    hCoeff n d * hCoeff n d >= prevCoeff (hCoeff n) d * hCoeff n (d + 1) :=
  hCoeff_logConcave_of_not_exception (by omega) hd (by
    intro h
    exact hd2 h.1)

/-- The unique failure location for `n >= 26`: the defect-two inequality. -/
theorem hCoeff_unique_failure {n : Nat} (hn : 26 <= n) :
    ¬ (hCoeff n 2 * hCoeff n 2 >= prevCoeff (hCoeff n) 2 * hCoeff n 3) ∧
      (forall d, 1 <= d -> d ≠ 2 ->
        hCoeff n d * hCoeff n d >=
          prevCoeff (hCoeff n) d * hCoeff n (d + 1)) :=
  ⟨logConcave_hCoeff_two_fails_of_twenty_six_le hn,
    fun _d hd hd2 => logConcave_hCoeff_away_from_two hn hd hd2⟩

/--
Manuscript Theorem (Exact log-concavity classification), coefficient layer:
`h_d^2 >= h_{d-1} h_{d+1}` for all `d >= 1`, with the sole exception of
`d = 2` when `n >= 26`.
-/
theorem coefficient_logConcavity_classification (n : Nat) (hn : 1 <= n) :
    (forall d, 1 <= d ->
        hCoeff n d * hCoeff n d >=
          prevCoeff (hCoeff n) d * hCoeff n (d + 1)) ↔
      n <= 25 := by
  constructor
  · intro hall
    by_contra hgt
    have hn26 : 26 <= n := by omega
    exact (hCoeff_unique_failure hn26).1 (hall 2 (by omega))
  · intro hupper
    exact logConcave_hCoeff_of_le_twenty_five hn hupper

end ThetaNNNOne
