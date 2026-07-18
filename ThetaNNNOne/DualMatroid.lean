import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Map
import Mathlib.Combinatorics.Matroid.Rank.ENat
import ThetaNNNOne.DualModel

/-!
# Dual matroid `N_n` as a parallel extension of `U_{3,4}`

The manuscript realises `N_n = M(Θ(n,n,n,1))*` as the parallel extension of the
uniform matroid `U_{3,4}` whose four parallel classes have sizes `n,n,n,1`.

In Mathlib this is the `comap` of `U_{3,4}` along the class-label map
`Edge n → Fin 4`.  Independence means: at most one element from each parallel
class, and at most three elements in total.
-/

open Set Function Matroid

namespace ThetaNNNOne

namespace DualModel

/-! ## Uniform matroid `U_{r,E}` -/

/-- The uniform matroid of rank `r` on a finite ground set `E`. -/
noncomputable def uniformOn {α : Type*} (E : Set α) (r : Nat) (hE : E.Finite) : Matroid α :=
  (IndepMatroid.ofFinite hE
    (Indep := fun I => I ⊆ E ∧ I.ncard ≤ r)
    (indep_empty := by simp)
    (indep_subset := by
      intro I J hJ hIJ
      exact ⟨hIJ.trans hJ.1, (ncard_le_ncard hIJ (hE.subset hJ.1)).trans hJ.2⟩)
    (indep_aug := by
      intro I J hI hJ hcard
      obtain ⟨e, heJ, heI⟩ :=
        exists_mem_notMem_of_ncard_lt_ncard hcard (hE.subset hI.1)
      refine ⟨e, heJ, heI, ⟨insert_subset (hJ.1 heJ) hI.1, ?_⟩⟩
      have hfinI : I.Finite := hE.subset hI.1
      rw [ncard_insert_of_notMem heI hfinI]
      exact Nat.succ_le_of_lt (lt_of_lt_of_le hcard hJ.2))
    (subset_ground := fun _ h => h.1)).matroid

@[simp] theorem uniformOn_ground {α : Type*} (E : Set α) (r : Nat) (hE : E.Finite) :
    (uniformOn E r hE).E = E :=
  rfl

@[simp] theorem uniformOn_indep_iff {α : Type*} {E : Set α} {r : Nat} {hE : E.Finite}
    {I : Set α} :
    (uniformOn E r hE).Indep I ↔ I ⊆ E ∧ I.ncard ≤ r := by
  simp [uniformOn]

/-! ## Class labels and `N_n` -/

/-- Embed `Fin 3` into `Fin 4` as the first three labels. -/
def classOfLarge (i : Fin 3) : Fin 4 :=
  ⟨i.1, by omega⟩

/-- Label of a ground-set element by its parallel class in `U_{3,4}`.
Classes `0,1,2` are the three size-`n` classes; class `3` is the tip. -/
def classLabel (n : Nat) : Edge n → Fin 4
  | Sum.inl (i, _) => classOfLarge i
  | Sum.inr _ => 3

@[simp] theorem classLabel_inl {n : Nat} (i : Fin 3) (j : Fin n) :
    classLabel n (Sum.inl (i, j)) = classOfLarge i :=
  rfl

@[simp] theorem classLabel_tip (n : Nat) : classLabel n (tip n) = 3 :=
  rfl

theorem classOfLarge_injective : Injective classOfLarge := by
  intro a b h
  apply Fin.ext
  simpa [classOfLarge] using congrArg Fin.val h

/-- The dual matroid `N_n`: parallel extension of `U_{3,4}` along `classLabel`. -/
noncomputable def N (n : Nat) : Matroid (Edge n) :=
  (uniformOn (univ : Set (Fin 4)) 3 finite_univ).comap (classLabel n)

@[simp] theorem N_ground (n : Nat) : (N n).E = univ := by
  simp [N]

theorem N_indep_iff {n : Nat} {I : Set (Edge n)} :
    (N n).Indep I ↔ (classLabel n '' I).ncard ≤ 3 ∧ InjOn (classLabel n) I := by
  simp [N]

/-- Independence: at most one edge per parallel class, and `|I| ≤ 3`. -/
theorem N_indep_iff' {n : Nat} {I : Set (Edge n)} :
    (N n).Indep I ↔ I.ncard ≤ 3 ∧ InjOn (classLabel n) I := by
  constructor
  · intro h
    obtain ⟨hcard, hinj⟩ := N_indep_iff.1 h
    rw [hinj.ncard_image] at hcard
    exact ⟨hcard, hinj⟩
  · intro ⟨hcard, hinj⟩
    exact N_indep_iff.2 ⟨by rwa [hinj.ncard_image], hinj⟩

instance N_finite (n : Nat) : (N n).Finite :=
  ⟨finite_univ⟩

/-- A concrete size-3 transversal of the three large classes. -/
def transversal3 (n : Nat) (hn : 1 ≤ n) : Set (Edge n) :=
  let j : Fin n := ⟨0, by omega⟩
  {Sum.inl (0, j), Sum.inl (1, j), Sum.inl (2, j)}

theorem transversal3_ncard (n : Nat) (hn : 1 ≤ n) :
    (transversal3 n hn).ncard = 3 := by
  let j : Fin n := ⟨0, by omega⟩
  simp only [transversal3]
  have hne01 : Sum.inl ((0 : Fin 3), j) ∉ ({Sum.inl (1, j), Sum.inl (2, j)} : Set (Edge n)) := by
    simp
  have hne12 : Sum.inl ((1 : Fin 3), j) ∉ ({Sum.inl ((2 : Fin 3), j)} : Set (Edge n)) := by
    simp
  rw [ncard_insert_of_notMem hne01, ncard_insert_of_notMem hne12, ncard_singleton]

theorem transversal3_inj (n : Nat) (hn : 1 ≤ n) :
    InjOn (classLabel n) (transversal3 n hn) := by
  intro a ha b hb hab
  simp only [transversal3, mem_insert_iff, mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp [classOfLarge] at hab ⊢

theorem transversal3_indep (n : Nat) (hn : 1 ≤ n) :
    (N n).Indep (transversal3 n hn) :=
  N_indep_iff'.2 ⟨(transversal3_ncard n hn).le, transversal3_inj n hn⟩

theorem transversal3_isBase (n : Nat) (hn : 1 ≤ n) :
    (N n).IsBase (transversal3 n hn) := by
  refine (transversal3_indep n hn).isBase_of_forall_insert ?_
  intro e he hi
  have hcard : (insert e (transversal3 n hn)).ncard ≤ 3 := (N_indep_iff'.1 hi).1
  have heB : e ∉ transversal3 n hn := he.2
  have hfin : (transversal3 n hn).Finite := (N_finite n).ground_finite.subset (subset_univ _)
  rw [ncard_insert_of_notMem heB hfin, transversal3_ncard n hn] at hcard
  exact Nat.not_succ_le_self _ hcard

theorem N_eRank {n : Nat} (hn : 1 ≤ n) : (N n).eRank = 3 := by
  have hB := transversal3_isBase n hn
  have henc : (transversal3 n hn).encard = 3 := by
    rw [← hB.indep.finite.cast_ncard_eq, transversal3_ncard n hn]
    simp
  rw [← hB.encard_eq_eRank, henc]

/-- Stage-8 target: defect counts of `N n` equal the coefficient model `hCoeff`. -/
def defectMatchesCoeff (n : Nat) : Prop :=
  DualModel.DefectMatchesCoeff n (N n)

end DualModel

end ThetaNNNOne
