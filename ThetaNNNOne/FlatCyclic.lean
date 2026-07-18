import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.Matroid.Loop
import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Combinatorics.Matroid.Minor.Delete

/-!
# Flat–cyclic duality (manuscript Lemma)

For a matroid `M` and its dual `M.dual`, a set `F ⊆ M.E` is a flat of `M` if and
only if the complement `S = M.E \ F` is cyclic in `M.dual` (i.e. the restriction
of `M.dual` to `S` has no coloops).  Moreover the defect of `S` equals the corank
of `F`:

```
|S| - rk_{M*}(S) = rk(M) - rk_M(F).
```

Consequently Whitney numbers of the second kind of `M` match the defect
sequence of `M.dual` after the index change `i ↦ rk(M) - i`.

This file formalizes that abstract duality using Mathlib matroids.  It does
not yet construct the graphic matroid of `Θ(n,n,n,1)`.
-/

open Set
open scoped Matroid

namespace ThetaNNNOne

namespace FlatCyclic

variable {α : Type*} {M : Matroid α}

/-- A set is cyclic if its restriction has no coloops (Oxley's formulation). -/
def IsCyclic (N : Matroid α) (S : Set α) : Prop :=
  S ⊆ N.E ∧ (N ↾ S).coloops = ∅

/-- Defect of a set as an `ℕ∞`-valued difference `|S| - rk(S)`. -/
noncomputable def defect (N : Matroid α) (S : Set α) : ℕ∞ :=
  S.encard - N.eRk S

/-- Whitney number of the second kind: number of flats of a given rank. -/
noncomputable def whitneySecond (M : Matroid α) (i : ℕ∞) : ℕ :=
  Nat.card { F : Set α // M.IsFlat F ∧ M.eRk F = i }

/-- Defect-sequence coefficient: number of cyclic sets of a given defect. -/
noncomputable def defectCount (N : Matroid α) (d : ℕ∞) : ℕ :=
  Nat.card { S : Set α // IsCyclic N S ∧ defect N S = d }

/-! ## Flat ↔ complement cyclic -/

/-- Key comparison: coloops of the dual restriction are exactly the elements of
the primal closure outside `F`. -/
lemma isColoop_dual_restrict_iff_mem_closure {F : Set α} {e : α}
    (he : e ∈ M.E \ F) :
    (M.dual ↾ (M.E \ F)).IsColoop e ↔ e ∈ M.closure F := by
  have hdel : M.dual ＼ F = M.dual ↾ (M.E \ F) := by
    rw [Matroid.delete_eq_restrict, Matroid.dual_ground]
  rw [← hdel, ← Matroid.dual_contract]
  rw [Matroid.dual_isColoop_iff_isLoop, Matroid.contract_isLoop_iff_mem_closure]
  exact and_iff_left he.2

lemma isCyclic_compl_iff_closure_subset {F : Set α} (_hF : F ⊆ M.E) :
    IsCyclic M.dual (M.E \ F) ↔ M.closure F ⊆ F := by
  unfold IsCyclic
  simp only [Matroid.dual_ground, and_iff_right (sdiff_subset : M.E \ F ⊆ M.E)]
  constructor
  · intro hcol e hecl
    by_contra heF
    have heE : e ∈ M.E := Matroid.mem_ground_of_mem_closure hecl
    have : (M.dual ↾ (M.E \ F)).IsColoop e :=
      (isColoop_dual_restrict_iff_mem_closure ⟨heE, heF⟩).2 hecl
    have : e ∈ (M.dual ↾ (M.E \ F)).coloops := this
    simp [hcol] at this
  · intro hcl
    ext e
    simp only [mem_empty_iff_false, iff_false]
    intro hecol
    have heS : e ∈ M.E \ F := Matroid.IsColoop.mem_ground hecol
    have : e ∈ M.closure F := (isColoop_dual_restrict_iff_mem_closure heS).1 hecol
    exact heS.2 (hcl this)

/-- Flat–cyclic duality, manuscript Lemma (i). -/
theorem isFlat_iff_compl_isCyclic {F : Set α} (hF : F ⊆ M.E) :
    M.IsFlat F ↔ IsCyclic M.dual (M.E \ F) := by
  rw [Matroid.isFlat_iff_closure_eq, isCyclic_compl_iff_closure_subset hF]
  constructor
  · intro h; rw [h]
  · intro h
    exact antisymm h (M.subset_closure F hF)

/-! ## Dual defect identity -/

/-- Manuscript identity: `|S| - rk_{M*}(S) = rk(M) - rk_M(E \ S)`, for finite matroids. -/
theorem defect_eq_corank [M.Finite] (S : Set α) (hS : S ⊆ M.E) :
    defect M.dual S = M.eRank - M.eRk (M.E \ S) := by
  unfold defect
  have h := Matroid.eRk_dual_add_eRank M S hS
  have hR : M.eRank ≠ ⊤ := (Matroid.eRank_ne_top_iff M).2 inferInstance
  have hSfin : S.encard ≠ ⊤ := by
    simpa [encard_ne_top_iff] using M.ground_finite.subset hS
  have hdualR : M.dual.eRk S ≠ ⊤ :=
    ne_top_of_le_ne_top hSfin (Matroid.eRk_le_encard _ _)
  have hFne : M.eRk (M.E \ S) ≠ ⊤ :=
    ne_top_of_le_ne_top hR (Matroid.eRk_le_eRank _ _)
  set r := M.eRank with hr
  set s := S.encard with hs
  set a := M.dual.eRk S with ha
  set f := M.eRk (M.E \ S) with hf
  clear_value r s a f
  lift r to ℕ using hR
  lift s to ℕ using hSfin
  lift a to ℕ using hdualR
  lift f to ℕ using hFne
  have hN : (a : ℕ∞) + r = f + s := by
    simpa [hr, hs, ha, hf] using h
  have hale : (a : ℕ∞) ≤ s := by
    simpa [ha, hs] using Matroid.eRk_le_encard M.dual S
  have hfle : (f : ℕ∞) ≤ r := by
    simpa [hf, hr] using Matroid.eRk_le_eRank M (M.E \ S)
  have hN' : a + r = f + s := by exact_mod_cast hN
  have hale' : a ≤ s := by exact_mod_cast hale
  have hfle' : f ≤ r := by exact_mod_cast hfle
  have : (s : ℕ∞) - a = (r : ℕ∞) - f := by
    exact_mod_cast (by omega : s - a = r - f)
  simpa [hr, hs, ha, hf] using this

theorem defect_compl_eq_corank [M.Finite] {F : Set α} (hF : F ⊆ M.E) :
    defect M.dual (M.E \ F) = M.eRank - M.eRk F := by
  rw [defect_eq_corank _ sdiff_subset, sdiff_sdiff_eq_self hF]

/-! ## Whitney / defect counting -/

private lemma eRank_sub_cancel {r a b : ℕ∞}
    (htop : r ≠ ⊤) (ha : a ≤ r) (hb : b ≤ r)
    (h : r - a = r - b) : a = b := by
  have ha_top : a ≠ ⊤ := ne_top_of_le_ne_top htop ha
  have hb_top : b ≠ ⊤ := ne_top_of_le_ne_top htop hb
  lift r to ℕ using htop with R hR
  lift a to ℕ using ha_top with A hA
  lift b to ℕ using hb_top with B hB
  have hN : R - A = R - B := by exact_mod_cast h
  have hale : A ≤ R := by exact_mod_cast ha
  have hble : B ≤ R := by exact_mod_cast hb
  have : A = B := by omega
  subst this
  simp [hA]

/-- Bijection between rank-`i` flats of `M` and defect-`(rk M - i)` cyclic sets of `M.dual`. -/
noncomputable def flatEquivCyclic [M.Finite] (i : ℕ∞) (hi : i ≤ M.eRank) :
    { F : Set α // M.IsFlat F ∧ M.eRk F = i } ≃
      { S : Set α // IsCyclic M.dual S ∧ defect M.dual S = M.eRank - i } where
  toFun := fun ⟨F, hFlat, hrk⟩ =>
    ⟨M.E \ F,
      (isFlat_iff_compl_isCyclic hFlat.subset_ground).1 hFlat, by
        rw [defect_compl_eq_corank hFlat.subset_ground, hrk]⟩
  invFun := fun ⟨S, hCyc, hdef⟩ =>
    ⟨M.E \ S, by
      have hS : S ⊆ M.E := by
        simpa [Matroid.dual_ground] using hCyc.1
      have hFlat : M.IsFlat (M.E \ S) := by
        rw [isFlat_iff_compl_isCyclic sdiff_subset]
        simpa [sdiff_sdiff_eq_self hS] using hCyc
      refine ⟨hFlat, ?_⟩
      have hcorank := defect_compl_eq_corank (F := M.E \ S) sdiff_subset
      simp only [sdiff_sdiff_eq_self hS] at hcorank
      have hEq : M.eRank - M.eRk (M.E \ S) = M.eRank - i := by
        rwa [← hcorank]
      exact eRank_sub_cancel ((Matroid.eRank_ne_top_iff M).2 inferInstance)
        (Matroid.eRk_le_eRank _ _) hi hEq⟩
  left_inv := by
    rintro ⟨F, hFlat, hrk⟩
    simp [sdiff_sdiff_eq_self hFlat.subset_ground]
  right_inv := by
    rintro ⟨S, hCyc, hdef⟩
    have hS : S ⊆ M.E := by simpa [Matroid.dual_ground] using hCyc.1
    simp [sdiff_sdiff_eq_self hS]

/-- Whitney numbers of `M` equal the defect sequence of `M.dual` (manuscript Lemma). -/
theorem whitneySecond_eq_defectCount [M.Finite] (i : ℕ∞) (hi : i ≤ M.eRank) :
    whitneySecond M i = defectCount M.dual (M.eRank - i) := by
  simpa [whitneySecond, defectCount] using Nat.card_congr (flatEquivCyclic (M := M) i hi)

end FlatCyclic

end ThetaNNNOne
