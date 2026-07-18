import ThetaNNNOne.LowDegree
import ThetaNNNOne.BinomialLemmas
import ThetaNNNOne.Relations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Defect one: `h_1^2 > h_0 h_2`

Proposition (Defect one) in `main.tex`: for every `n >= 1`,
`h_1^2 - h_0 h_2 = n(n^5 + 3n^4 - 3n^3 - 2n^2 + 3n - 1) > 0`.
-/

namespace ThetaNNNOne

/-! ## Closed forms over `Rat` -/

private theorem a_one_closed_rat (n : Nat) :
    (a n 1 : Rat) = (n : Rat) * ((n : Rat) - 1) / 2 := by
  by_cases hn : 1 <= n
  · have h := two_mul_a_one n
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
  · have : n = 0 := by omega
    subst this
    simp [a, Nat.choose]

private theorem a_two_closed_rat (n : Nat) :
    (a n 2 : Rat) = (n : Rat) * ((n : Rat) - 1) * ((n : Rat) - 2) / 6 := by
  by_cases hn : 2 <= n
  · have h := three_mul_a_two n
    have hcast : (3 : Rat) * (a n 2 : Rat) =
        (a n 1 : Rat) * ((n : Rat) - 2) := by
      have h' : (3 : Rat) * (a n 2 : Rat) =
          (a n 1 : Rat) * ((n - 2 : Nat) : Rat) := by
        exact_mod_cast h
      have hnminus : ((n - 2 : Nat) : Rat) = (n : Rat) - 2 := by
        have hInt : ((n - 2 : Nat) : Int) = (n : Int) - 2 := by omega
        exact_mod_cast hInt
      simpa [hnminus] using h'
    rw [a_one_closed_rat n] at hcast
    linarith
  · have : n <= 1 := by omega
    interval_cases n <;> simp [a, Nat.choose]

/-- The manuscript quintic factor. -/
def defectOneQuintic (n : Rat) : Rat :=
  n ^ 5 + 3 * n ^ 4 - 3 * n ^ 3 - 2 * n ^ 2 + 3 * n - 1

/-- The quintic factor is positive for every `n >= 1`. -/
theorem defect_one_quintic_pos {n : Nat} (hn : 1 <= n) :
    0 < defectOneQuintic (n : Rat) := by
  unfold defectOneQuintic
  by_cases hn2 : 2 <= n
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hn2
    subst ht
    have hcast : ((2 + t : Nat) : Rat) = 2 + (t : Rat) := by push_cast; ring
    rw [hcast]
    ring_nf
    have ht0 : (0 : Rat) <= (t : Rat) := by positivity
    positivity
  · interval_cases n
    · norm_num

/-- Manuscript closed form of the defect-one gap, as an `Int` difference. -/
theorem defect_one_identity (n : Nat) :
    ((hCoeff n 1 * hCoeff n 1 : Int) - (hCoeff n 0 * hCoeff n 2 : Int) : Rat) =
      (n : Rat) * defectOneQuintic (n : Rat) := by
  have hf1 : fCoeff n 1 = a n 1 := fCoeff_pos (by decide)
  have hf2 : fCoeff n 2 = a n 2 := fCoeff_pos (by decide)
  have h0 : hCoeff n 0 = 1 := hCoeff_zero n
  simp only [hCoeff_one, hCoeff_two, hf1, hf2, h0, defectOneQuintic]
  push_cast
  rw [a_one_closed_rat n, a_two_closed_rat n]
  ring

/-- Strict defect-one inequality over `Int`. -/
theorem defect_one_strict {n : Nat} (hn : 1 <= n) :
    (hCoeff n 0 * hCoeff n 2 : Int) < (hCoeff n 1 * hCoeff n 1 : Int) := by
  have hid := defect_one_identity n
  have hpos := defect_one_quintic_pos hn
  have hnpos : (0 : Rat) < n := by exact_mod_cast (show 0 < n by omega)
  have hdiff_pos :
      (0 : Rat) <
        ((hCoeff n 1 * hCoeff n 1 : Int) - (hCoeff n 0 * hCoeff n 2 : Int) : Rat) := by
    rw [hid]
    exact mul_pos hnpos hpos
  exact_mod_cast (sub_pos.mp hdiff_pos)

/-- Defect one as a nonnegative Nat gap: `h_1^2 >= h_0 h_2`. -/
theorem defect_one_nonneg (n : Nat) :
    hCoeff n 1 * hCoeff n 1 >= hCoeff n 0 * hCoeff n 2 := by
  by_cases hn : 1 <= n
  · have hlt := defect_one_strict hn
    have : (hCoeff n 0 * hCoeff n 2 : Int) <= (hCoeff n 1 * hCoeff n 1 : Int) :=
      le_of_lt hlt
    exact_mod_cast this
  · have : n = 0 := by omega
    subst n
    native_decide

/-- Log-concavity of `h` at index `1`. -/
theorem logConcave_hCoeff_one (n : Nat) :
    hCoeff n 1 * hCoeff n 1 >= prevCoeff (hCoeff n) 1 * hCoeff n 2 := by
  simp only [prevCoeff, hCoeff_zero]
  exact defect_one_nonneg n

end ThetaNNNOne
