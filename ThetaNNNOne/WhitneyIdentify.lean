import Mathlib.Combinatorics.Matroid.Dual
import Mathlib.Combinatorics.Matroid.Rank.ENat
import ThetaNNNOne.DefectMatch
import ThetaNNNOne.WhitneyTransfer

/-!
# Discharging `WhitneyIdentifies` via `N.dual`

The manuscript takes `M_n = M(Θ(n,n,n,1))` with dual `N_n`.  On the dual
ground set already formalized here, the finite matroid `(N n).dual` has the
correct rank `3n-2` and, by flat–cyclic duality plus `defectMatchesCoeff_holds`,
its Whitney numbers of the second kind match `hCoeff` after reindexing.

This file therefore discharges `WhitneyIdentifies` for the concrete sequence
`whitneyNDual`, without yet constructing an explicit graphic presentation of
`Θ(n,n,n,1)` (that presentation would be isomorphic to `(N n).dual`).
-/

open Set Matroid

namespace ThetaNNNOne

namespace DualModel

/-- Primal matroid on the dual ground set: `N_n^*`. -/
noncomputable def M (n : Nat) : Matroid (Edge n) :=
  (N n).dual

@[simp] theorem M_dual_eq_N (n : Nat) : (M n).dual = N n := by
  simp [M]

@[simp] theorem M_ground (n : Nat) : (M n).E = univ := by
  simp [M]

theorem encard_N_ground (n : Nat) : (N n).E.encard = ↑(3 * n + 1) := by
  simp [N_ground, encard_univ]

/-- Rank of `N_n^*` equals the manuscript formula `rankM n = 3n - 2`. -/
theorem M_eRank {n : Nat} (hn : 1 ≤ n) : (M n).eRank = ↑(rankM n) := by
  have hsum := eRank_add_eRank_dual (N n)
  have hN : (N n).eRank = (3 : ℕ∞) := by
    simpa using N_eRank hn
  have hE := encard_N_ground n
  have htarget : (3 : ℕ∞) + ↑(rankM n) = ↑(3 * n + 1) := by
    simp only [rankM]
    norm_cast
    omega
  have hsum' : (3 : ℕ∞) + (M n).eRank = ↑(3 * n + 1) := by
    simpa [M, hN, hE] using hsum
  exact WithTop.add_left_cancel (by decide : (3 : ℕ∞) ≠ ⊤)
    (hsum'.trans htarget.symm)

/-- Whitney numbers of the second kind for `N_n^*`. -/
noncomputable def whitneyNDual (n i : Nat) : Nat :=
  FlatCyclic.whitneySecond (M n) ↑i

/-- The flat–cyclic identification holds for `whitneyNDual`. -/
theorem whitneyIdentifies_whitneyNDual : WhitneyIdentifies whitneyNDual := by
  intro n i hn hi
  have hR : (M n).eRank = ↑(rankM n) := M_eRank hn
  have hiE : (i : ℕ∞) ≤ (M n).eRank := by
    rw [hR]
    exact_mod_cast hi
  unfold whitneyNDual defectOf
  rw [FlatCyclic.whitneySecond_eq_defectCount (M := M n) _ hiE, M_dual_eq_N, hR]
  have hsub : (↑(rankM n) : ℕ∞) - (i : ℕ∞) = ↑(rankM n - i) := by
    norm_cast
  rw [hsub, defectMatchesCoeff_holds n hn]

/-- Unconditional Whitney log-concavity classification for `N_n^*`. -/
theorem whitneyNDual_logConcavity_classification (n : Nat) (hn : 1 ≤ n) :
    (∀ i, 1 ≤ i → i + 1 ≤ rankM n →
        whitneyNDual n i * whitneyNDual n i ≥
          whitneyNDual n (i - 1) * whitneyNDual n (i + 1)) ↔
      n ≤ 25 :=
  whitney_logConcavity_classification whitneyIdentifies_whitneyNDual n hn

/-- Unique Whitney failure for `N_n^*` when `n ≥ 26`: at rank `i = 3n - 4`. -/
theorem whitneyNDual_unique_failure {n : Nat} (hn : 26 ≤ n) :
    let i := whitneyOf n 2
    ¬ (whitneyNDual n i * whitneyNDual n i ≥
          whitneyNDual n (i - 1) * whitneyNDual n (i + 1)) ∧
      (∀ j, 1 ≤ j → j + 1 ≤ rankM n → defectOf n j ≠ 2 →
        whitneyNDual n j * whitneyNDual n j ≥
          whitneyNDual n (j - 1) * whitneyNDual n (j + 1)) :=
  whitney_unique_failure whitneyIdentifies_whitneyNDual hn

end DualModel

end ThetaNNNOne
