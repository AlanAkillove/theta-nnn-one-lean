import ThetaNNNOne.MainCoefficient

/-!
# Whitney-number transfer (under the flat–cyclic identification)

The manuscript identifies Whitney numbers of the second kind of the graphic
matroid `M_n = M(Θ(n,n,n,1))` with the defect coefficients of the dual
`N_n = M_n^*` via

```
W_i(M_n) = h_{r-i}(N_n),    r = 3n - 2.
```

This file does **not** formalize graphs, graphic matroids, or duality.
Instead it records the rank formula and proves that, once the identification
is assumed as a hypothesis on a sequence `W`, the coefficient classification
transfers to Whitney indices.  The unique failure for `n ≥ 26` occurs at
defect `d = 2`, i.e. at Whitney rank `i = r - 2 = 3n - 4`.
-/

namespace ThetaNNNOne

/-- Rank of the graphic matroid `M(Θ(n,n,n,1))`.
Uses Nat truncated subtraction; only meaningful for `n ≥ 1`
(where it equals `3n - 2` in ℤ). -/
def rankM (n : Nat) : Nat := 3 * n - 2

/-- `rankM n` coincides with the manuscript formula `3n - 2` (Nat truncated). -/
theorem rankM_eq (n : Nat) : rankM n = 3 * n - 2 := rfl

theorem rankM_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ rankM n := by
  simp only [rankM_eq]
  omega

/-- Defect index corresponding to a Whitney rank index `i`. -/
def defectOf (n i : Nat) : Nat := rankM n - i

/-- Whitney index corresponding to a defect `d`. -/
def whitneyOf (n d : Nat) : Nat := rankM n - d

theorem whitneyOf_defect_two {n : Nat} (hn : 1 <= n) :
    whitneyOf n 2 = 3 * n - 4 := by
  unfold whitneyOf rankM
  omega

/--
Hypothesis packaging the flat–cyclic identification
`W_i(M_n) = h_{r-i}(N_n)` for indices `i ≤ r`.
-/
def WhitneyIdentifies (W : Nat → Nat → Nat) : Prop :=
  ∀ n i, 1 <= n → i <= rankM n → W n i = hCoeff n (defectOf n i)

private theorem defectOf_pred {n i : Nat}
    (hi0 : 1 <= i) (hle : i <= rankM n) :
    defectOf n (i - 1) = defectOf n i + 1 := by
  cases i with
  | zero => cases hi0
  | succ i =>
      simp only [Nat.succ_sub_one, defectOf]
      -- `rankM n - i = rankM n - (i + 1) + 1`
      have : i + 1 <= rankM n := hle
      omega

private theorem defectOf_succ (n i : Nat) :
    defectOf n (i + 1) = defectOf n i - 1 := by
  simp only [defectOf]
  omega

private theorem defectOf_pos {n i : Nat}
    (_hi0 : 1 <= i) (hi : i + 1 <= rankM n) :
    1 <= defectOf n i := by
  simp only [defectOf]
  omega

/-- Under the identification, a Whitney consecutive triple matches a defect
consecutive triple (reindexed). -/
theorem whitney_gap_eq_hCoeff_gap {W : Nat → Nat → Nat}
    (hW : WhitneyIdentifies W) {n i : Nat}
    (hn : 1 <= n) (hi : i + 1 <= rankM n) (hi0 : 1 <= i) :
    (W n i * W n i >= W n (i - 1) * W n (i + 1)) ↔
      (hCoeff n (defectOf n i) * hCoeff n (defectOf n i) >=
        prevCoeff (hCoeff n) (defectOf n i) *
          hCoeff n (defectOf n i + 1)) := by
  have hi_le : i <= rankM n := Nat.le_trans (Nat.le_succ i) hi
  have hi_pred : i - 1 <= rankM n := Nat.le_trans (Nat.sub_le i 1) hi_le
  have hWi := hW n i hn hi_le
  have hWpred := hW n (i - 1) hn hi_pred
  have hWsucc := hW n (i + 1) hn hi
  have hd_pos := defectOf_pos hi0 hi
  have hpred := defectOf_pred (n := n) hi0 hi_le
  have hsucc := defectOf_succ n i
  rw [hWi, hWpred, hWsucc, hpred, hsucc]
  cases hd : defectOf n i with
  | zero =>
      rw [hd] at hd_pos
      exact absurd hd_pos (by decide)
  | succ k =>
      simp only [prevCoeff_succ]
      constructor <;> intro h <;> simpa [Nat.mul_comm] using h

/-- Coefficient classification transferred to Whitney indices. -/
theorem whitney_logConcave_classified {W : Nat → Nat → Nat}
    (hW : WhitneyIdentifies W) {n i : Nat}
    (hn : 1 <= n) (hi0 : 1 <= i) (hi : i + 1 <= rankM n) :
    (W n i * W n i >= W n (i - 1) * W n (i + 1)) ↔
      ¬ (defectOf n i = 2 ∧ 26 <= n) := by
  have hd := defectOf_pos hi0 hi
  rw [whitney_gap_eq_hCoeff_gap hW hn hi hi0]
  exact hCoeff_logConcave_classified hn hd

/-- For `n <= 25`, every interior Whitney consecutive triple is log-concave. -/
theorem whitney_logConcave_of_le_twenty_five {W : Nat → Nat → Nat}
    (hW : WhitneyIdentifies W) {n : Nat}
    (hn : 1 <= n) (hupper : n <= 25) :
    ∀ i, 1 <= i → i + 1 <= rankM n →
      W n i * W n i >= W n (i - 1) * W n (i + 1) := by
  intro i hi0 hi
  exact (whitney_logConcave_classified hW hn hi0 hi).mpr (by
    intro h
    omega)

/-- Unique Whitney failure for `n >= 26`: at rank `i = 3n - 4` (defect 2). -/
theorem whitney_unique_failure {W : Nat → Nat → Nat}
    (hW : WhitneyIdentifies W) {n : Nat} (hn : 26 <= n) :
    let i := whitneyOf n 2
    ¬ (W n i * W n i >= W n (i - 1) * W n (i + 1)) ∧
      (∀ j, 1 <= j → j + 1 <= rankM n → defectOf n j ≠ 2 →
        W n j * W n j >= W n (j - 1) * W n (j + 1)) := by
  intro i
  have hn1 : 1 <= n := by omega
  have hi0 : 1 <= i := by
    unfold i whitneyOf rankM
    omega
  have hi : i + 1 <= rankM n := by
    unfold i whitneyOf rankM
    omega
  have hd2 : defectOf n i = 2 := by
    unfold i defectOf whitneyOf
    omega
  constructor
  · intro hge
    have := (whitney_logConcave_classified hW hn1 hi0 hi).mp hge
    exact this ⟨hd2, hn⟩
  · intro j hj0 hj hdne
    exact (whitney_logConcave_classified hW hn1 hj0 hj).mpr (by
      intro h
      exact hdne h.1)

/--
Manuscript main theorem, Whitney layer, **conditional** on the flat–cyclic
identification `W_i = h_{r-i}`: the full Whitney sequence is log-concave
throughout iff `n <= 25`.
-/
theorem whitney_logConcavity_classification {W : Nat → Nat → Nat}
    (hW : WhitneyIdentifies W) (n : Nat) (hn : 1 <= n) :
    (∀ i, 1 <= i → i + 1 <= rankM n →
        W n i * W n i >= W n (i - 1) * W n (i + 1)) ↔
      n <= 25 := by
  constructor
  · intro hall
    by_contra hgt
    have hn26 : 26 <= n := by omega
    have hfail := (whitney_unique_failure hW hn26).1
    have hi0 : 1 <= whitneyOf n 2 := by
      unfold whitneyOf rankM
      omega
    have hi : whitneyOf n 2 + 1 <= rankM n := by
      unfold whitneyOf rankM
      omega
    exact hfail (hall (whitneyOf n 2) hi0 hi)
  · intro hupper
    exact whitney_logConcave_of_le_twenty_five hW hn hupper

end ThetaNNNOne
