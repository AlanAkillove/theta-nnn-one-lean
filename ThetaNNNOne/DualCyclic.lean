import Mathlib.Combinatorics.Matroid.Loop
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import ThetaNNNOne.DualMatroid
import ThetaNNNOne.FlatCyclic

/-!
# Cyclic sets and defects in the dual matroid `N_n`

Manuscript analysis of cyclic sets of `N_n`:

* Without the tip: every occupied large class must have size at least `2`.
* With the tip: all three large classes must be nonempty.

The rank of a set `S` equals `min(3, #occupied classes)`.
-/

open Set Function Matroid
open scoped Matroid

namespace ThetaNNNOne

namespace DualModel

/-! ## Occupied classes -/

/-- Parallel-class labels appearing in `S`. -/
def labels (n : Nat) (S : Set (Edge n)) : Set (Fin 4) :=
  classLabel n '' S

theorem labels_mono {n : Nat} {S T : Set (Edge n)} (h : S ⊆ T) :
    labels n S ⊆ labels n T :=
  image_mono h

theorem classLabel_inl_ne_three {n : Nat} (p : Fin 3 × Fin n) :
    classLabel n (Sum.inl p) ≠ (3 : Fin 4) := by
  obtain ⟨i, j⟩ := p
  intro h
  have : i.val = 3 := by
    simpa [classLabel, classOfLarge, Fin.ext_iff] using h
  exact (Nat.ne_of_lt i.isLt) this

theorem tip_mem_iff_three_mem_labels {n : Nat} {S : Set (Edge n)} :
    tip n ∈ S ↔ (3 : Fin 4) ∈ labels n S := by
  constructor
  · intro h; exact ⟨tip n, h, rfl⟩
  · rintro ⟨e, heS, he⟩
    cases e with
    | inl p => exact (classLabel_inl_ne_three p he).elim
    | inr u => cases u; simpa [tip] using heS

/-- `e` is the unique element of its parallel class inside `S`. -/
def UniqueInClass (n : Nat) (S : Set (Edge n)) (e : Edge n) : Prop :=
  e ∈ S ∧ ∀ e' ∈ S, classLabel n e' = classLabel n e → e' = e

theorem labels_sdiff_of_unique {n : Nat} {S : Set (Edge n)} {e : Edge n}
    (hU : UniqueInClass n S e) :
    labels n (S \ {e}) = labels n S \ {classLabel n e} := by
  ext ℓ
  simp only [labels, mem_image, mem_sdiff, mem_singleton_iff]
  constructor
  · rintro ⟨x, ⟨hxS, hxe⟩, rfl⟩
    refine ⟨⟨x, hxS, rfl⟩, fun hlab => hxe (hU.2 x hxS hlab)⟩
  · rintro ⟨⟨x, hxS, rfl⟩, hne⟩
    exact ⟨x, ⟨hxS, fun hx => hne (hx ▸ rfl)⟩, rfl⟩

theorem labels_sdiff_of_not_unique {n : Nat} {S : Set (Edge n)} {e : Edge n}
    (heS : e ∈ S) (hNU : ¬ UniqueInClass n S e) :
    labels n (S \ {e}) = labels n S := by
  have : ∃ e' ∈ S, e' ≠ e ∧ classLabel n e' = classLabel n e := by
    simp only [UniqueInClass, not_and, not_forall, exists_prop] at hNU
    obtain ⟨e', he'S, hlab, hne⟩ := hNU heS
    exact ⟨e', he'S, hne, hlab⟩
  obtain ⟨e', he'S, hne, helab⟩ := this
  ext ℓ
  simp only [labels, mem_image, mem_sdiff, mem_singleton_iff]
  constructor
  · rintro ⟨x, ⟨hxS, _⟩, rfl⟩; exact ⟨x, hxS, rfl⟩
  · rintro ⟨x, hxS, rfl⟩
    by_cases hx : x = e
    · subst hx
      exact ⟨e', ⟨he'S, hne⟩, helab⟩
    · exact ⟨x, ⟨hxS, hx⟩, rfl⟩

theorem labels_ncard_le_three_of_tip_not_mem {n : Nat} {S : Set (Edge n)}
    (htip : tip n ∉ S) : (labels n S).ncard ≤ 3 := by
  have hsub : labels n S ⊆ ({0, 1, 2} : Set (Fin 4)) := by
    intro ℓ hℓ
    obtain ⟨x, hxS, rfl⟩ := (show ℓ ∈ classLabel n '' S from hℓ)
    cases x with
    | inl p =>
        change classOfLarge p.1 ∈ ({0, 1, 2} : Set (Fin 4))
        have : p.1.val = 0 ∨ p.1.val = 1 ∨ p.1.val = 2 := by omega
        rcases this with h | h | h
        · left; exact Fin.ext h
        · right; left; exact Fin.ext h
        · right; right; exact Fin.ext h
    | inr u =>
        cases u
        exact (htip (by simpa [tip] using hxS)).elim
  have hcard : ({0, 1, 2} : Set (Fin 4)).ncard = 3 := by
    have h0 : (0 : Fin 4) ∉ ({1, 2} : Set (Fin 4)) := by decide
    have h1 : (1 : Fin 4) ∉ ({2} : Set (Fin 4)) := by decide
    rw [show ({0, 1, 2} : Set (Fin 4)) = insert (0 : Fin 4) {1, 2} from rfl,
      ncard_insert_of_notMem h0,
      show ({1, 2} : Set (Fin 4)) = insert (1 : Fin 4) {2} from rfl,
      ncard_insert_of_notMem h1, ncard_singleton]
  exact (ncard_le_ncard hsub (Set.toFinite _)).trans_eq hcard

/-! ## Rank formula -/

private theorem exists_transversal_of_labels {n : Nat} (S : Set (Edge n)) (k : Nat)
    (hk : k ≤ (labels n S).ncard) :
    ∃ I ⊆ S, I.ncard = k ∧ InjOn (classLabel n) I := by
  classical
  obtain ⟨L, hLsub, hLcard⟩ := exists_subset_card_eq hk
  have hrep : ∀ ℓ, ∃ e : Edge n, ℓ ∈ L → e ∈ S ∧ classLabel n e = ℓ := by
    intro ℓ
    by_cases hℓ : ℓ ∈ L
    · obtain ⟨e, heS, heq⟩ := hLsub hℓ
      exact ⟨e, fun _ => ⟨heS, heq⟩⟩
    · refine ⟨tip n, fun h => (hℓ h).elim⟩
  choose φ hφ using hrep
  refine ⟨φ '' L, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨ℓ, hℓ, rfl⟩ := he
    exact (hφ ℓ hℓ).1
  · have hinjφ : InjOn φ L := by
      intro a ha b hb heq
      have := congrArg (classLabel n) heq
      rwa [(hφ a ha).2, (hφ b hb).2] at this
    rw [hinjφ.ncard_image, hLcard]
  · intro a ha b hb hab
    obtain ⟨ℓa, hℓa, rfl⟩ := ha
    obtain ⟨ℓb, hℓb, rfl⟩ := hb
    have : ℓa = ℓb := by
      have := hab
      rwa [(hφ ℓa hℓa).2, (hφ ℓb hℓb).2] at this
    subst this; rfl

/-- In `N_n`, the rank of `S` is the number of occupied classes, capped at `3`. -/
theorem N_eRk_eq (n : Nat) (S : Set (Edge n)) :
    (N n).eRk S = ↑(min (labels n S).ncard 3) := by
  classical
  have hfinL : (labels n S).Finite :=
    ((N_finite n).ground_finite.subset (subset_univ (s := S))).image _
  refine le_antisymm ?_ ?_
  · rw [eRk_le_iff]
    intro I hIS hI
    obtain ⟨hcard, hinj⟩ := N_indep_iff'.1 hI
    have hIfin : I.Finite := hI.finite
    have hIl : (labels n I).ncard = I.ncard := by
      simpa [labels] using hinj.ncard_image
    have hle : I.ncard ≤ (labels n S).ncard := by
      rw [← hIl]
      exact ncard_le_ncard (labels_mono hIS) hfinL
    calc
      I.encard = ↑I.ncard := hIfin.cast_ncard_eq.symm
      _ ≤ ↑(min (labels n S).ncard 3) := Nat.cast_le.2 (le_min hle hcard)
  · set k := min (labels n S).ncard 3
    obtain ⟨I, hIS, hIcard, hinj⟩ :=
      exists_transversal_of_labels S k (min_le_left _ _)
    have hIindep : (N n).Indep I :=
      N_indep_iff'.2 ⟨hIcard.symm ▸ min_le_right _ _, hinj⟩
    have hle : I.encard ≤ (N n).eRk S :=
      hIindep.encard_le_eRk_of_subset hIS
    rwa [← hIindep.finite.cast_ncard_eq, hIcard] at hle

theorem N_eRk_eq_of_labels_le {n : Nat} {S : Set (Edge n)}
    (h : (labels n S).ncard ≤ 3) :
    (N n).eRk S = (labels n S).ncard := by
  rw [N_eRk_eq, min_eq_left h]

/-! ## Coloop / cyclic characterisation -/

private theorem isColoop_restrict_iff_eRk_succ {α : Type*} {M : Matroid α} {E : Set α} {e : α}
    [RankFinite (M ↾ E)] (he : e ∈ E) :
    (M ↾ E).IsColoop e ↔ M.eRk E = M.eRk (E \ {e}) + 1 := by
  have hss : E \ {e} ⊆ E := sdiff_subset
  have hEr : (M ↾ E).eRank = M.eRk E := eRank_restrict _ _
  have hEr' : (M ↾ E).eRk (E \ {e}) = M.eRk (E \ {e}) := restrict_eRk_eq _ hss
  have hle : M.eRk (E \ {e}) ≤ M.eRk E := M.eRk_mono hss
  have hbound : M.eRk E ≤ M.eRk (E \ {e}) + 1 := by
    have : insert e (E \ {e}) = E := by
      ext x; by_cases hx : x = e <;> simp [hx, he]
    calc
      M.eRk E = M.eRk (insert e (E \ {e})) := by rw [this]
      _ ≤ M.eRk (E \ {e}) + 1 := eRk_insert_le_add_one _ _ _
  have htop : M.eRk (E \ {e}) ≠ ⊤ :=
    ne_top_of_le_ne_top ((eRank_ne_top_iff (M ↾ E)).2 inferInstance)
      (by rw [← hEr']; exact (M ↾ E).eRk_le_eRank _)
  rw [isColoop_iff_sdiff_not_spanning, restrict_ground_eq,
    spanning_iff_eRk_le (M := M ↾ E) (X := E \ {e}) hss, hEr, hEr']
  constructor
  · intro hns
    have hne : M.eRk (E \ {e}) ≠ M.eRk E := fun heq => hns (heq ▸ le_rfl)
    have hlt : M.eRk (E \ {e}) < M.eRk E := lt_of_le_of_ne hle hne
    exact le_antisymm hbound ((ENat.add_one_le_iff htop).2 hlt)
  · intro hr hs
    rw [hr] at hs
    exact (not_le_of_gt ((ENat.lt_add_one_iff htop).2 le_rfl)) hs

theorem isColoop_N_restrict_iff {n : Nat} {S : Set (Edge n)} {e : Edge n}
    (heS : e ∈ S) :
    ((N n) ↾ S).IsColoop e ↔
      UniqueInClass n S e ∧ (labels n S).ncard ≤ 3 := by
  classical
  haveI : RankFinite ((N n) ↾ S) := inferInstance
  rw [isColoop_restrict_iff_eRk_succ heS, N_eRk_eq, N_eRk_eq]
  by_cases hU : UniqueInClass n S e
  · have hlab := labels_sdiff_of_unique hU
    have heLab : classLabel n e ∈ labels n S := ⟨e, heS, rfl⟩
    have hdrop : (labels n (S \ {e})).ncard + 1 = (labels n S).ncard := by
      rw [hlab, ncard_sdiff_singleton_add_one heLab]
    constructor
    · intro h
      have hnat : min (labels n S).ncard 3 =
          min (labels n (S \ {e})).ncard 3 + 1 := by exact_mod_cast h
      refine ⟨hU, ?_⟩
      omega
    · intro ⟨_, hle⟩
      have hle' : (labels n (S \ {e})).ncard ≤ 3 := by omega
      change (↑(min (labels n S).ncard 3) : ℕ∞) =
        ↑(min (labels n (S \ {e})).ncard 3) + 1
      rw [min_eq_left hle, min_eq_left hle', ← hdrop, Nat.cast_add, Nat.cast_one]
  · have hlab := labels_sdiff_of_not_unique heS hU
    constructor
    · intro h
      simp [hlab] at h
      have hk : (↑(min (labels n S).ncard 3) : ℕ∞) ≠ ⊤ := ENat.coe_ne_top _
      exact absurd h (ne_of_lt ((ENat.lt_add_one_iff hk).2 le_rfl))
    · intro ⟨hU', _⟩
      exact absurd hU' hU

theorem uniqueInClass_tip {n : Nat} {S : Set (Edge n)} (htip : tip n ∈ S) :
    UniqueInClass n S (tip n) := by
  refine ⟨htip, fun e' he'S hlab => ?_⟩
  cases e' with
  | inl p =>
      exact (classLabel_inl_ne_three p (hlab.trans (classLabel_tip n))).elim
  | inr u => cases u; rfl

/-- Cyclic sets of `N_n`: either (no tip, no singleton classes) or
(tip present and all four labels occupied). -/
theorem isCyclic_N_iff {n : Nat} {S : Set (Edge n)} :
    FlatCyclic.IsCyclic (N n) S ↔
      S ⊆ univ ∧
        ((tip n ∉ S ∧ ∀ e ∈ S, ¬ UniqueInClass n S e) ∨
          (tip n ∈ S ∧ (labels n S).ncard = 4)) := by
  classical
  unfold FlatCyclic.IsCyclic
  simp only [N_ground, and_iff_right (subset_univ S)]
  constructor
  · intro hcol
    by_cases htip : tip n ∈ S
    · right
      refine ⟨htip, ?_⟩
      by_contra hne
      have hle : (labels n S).ncard ≤ 3 := by
        have h4 : (labels n S).ncard ≤ 4 := by
          have : (labels n S).ncard ≤ (univ : Set (Fin 4)).ncard :=
            ncard_le_ncard (subset_univ _) finite_univ
          simpa [ncard_univ, Nat.card_fin] using this
        omega
      have : tip n ∈ ((N n) ↾ S).coloops :=
        (isColoop_N_restrict_iff htip).2 ⟨uniqueInClass_tip htip, hle⟩
      simp [hcol] at this
    · left
      refine ⟨htip, fun e heS hU => ?_⟩
      have hle := labels_ncard_le_three_of_tip_not_mem htip
      have : e ∈ ((N n) ↾ S).coloops :=
        (isColoop_N_restrict_iff heS).2 ⟨hU, hle⟩
      simp [hcol] at this
  · intro h
    ext e
    simp only [mem_empty_iff_false, iff_false]
    intro hecol
    have heS : e ∈ S := IsColoop.mem_ground hecol
    have hU3 := (isColoop_N_restrict_iff heS).1 hecol
    rcases h with ⟨_htip, hno⟩ | ⟨_htip, h4⟩
    · exact hno e heS hU3.1
    · exact absurd hU3.2 (by omega)

/-! ## Defect formulas -/

theorem defect_eq_ncard_sub_labels {n : Nat} (S : Set (Edge n))
    (hle : (labels n S).ncard ≤ 3) :
    FlatCyclic.defect (N n) S = ↑S.ncard - ↑(labels n S).ncard := by
  unfold FlatCyclic.defect
  have hfin : S.Finite := (N_finite n).ground_finite.subset (subset_univ _)
  rw [N_eRk_eq_of_labels_le hle, ← hfin.cast_ncard_eq]

/-- With the tip and all four classes occupied, defect is `|S| - 3`. -/
theorem defect_of_full_labels {n : Nat} {S : Set (Edge n)}
    (h4 : (labels n S).ncard = 4) :
    FlatCyclic.defect (N n) S = ↑S.ncard - 3 := by
  unfold FlatCyclic.defect
  have hfin : S.Finite := (N_finite n).ground_finite.subset (subset_univ _)
  rw [N_eRk_eq, h4, min_eq_right (by decide : 3 ≤ 4), ← hfin.cast_ncard_eq]
  rfl

/-- Empty set is cyclic of defect `0`. -/
theorem isCyclic_empty (n : Nat) :
    FlatCyclic.IsCyclic (N n) (∅ : Set (Edge n)) := by
  rw [isCyclic_N_iff]
  simp [UniqueInClass]

theorem defect_empty (n : Nat) :
    FlatCyclic.defect (N n) (∅ : Set (Edge n)) = 0 := by
  simp [FlatCyclic.defect]

theorem defectCount_zero_pos (n : Nat) :
    0 < FlatCyclic.defectCount (N n) 0 := by
  haveI : Nonempty
      { S : Set (Edge n) //
        FlatCyclic.IsCyclic (N n) S ∧ FlatCyclic.defect (N n) S = 0 } :=
    ⟨⟨∅, isCyclic_empty n, defect_empty n⟩⟩
  haveI : Finite
      { S : Set (Edge n) //
        FlatCyclic.IsCyclic (N n) S ∧ FlatCyclic.defect (N n) S = 0 } :=
    Subtype.finite
  simp [FlatCyclic.defectCount]

/-! ## Slice sizes -/

/-- Elements of large class `i` inside `S`. -/
def largeSlice (n : Nat) (S : Set (Edge n)) (i : Fin 3) : Set (Edge n) :=
  { e ∈ S | classLabel n e = classOfLarge i }

theorem largeSlice_ncard_ne_one_of_cyclic_no_tip {n : Nat} {S : Set (Edge n)} {i : Fin 3}
    (hC : FlatCyclic.IsCyclic (N n) S) (htip : tip n ∉ S) :
    (largeSlice n S i).ncard ≠ 1 := by
  classical
  intro h1
  obtain ⟨e, heq⟩ := ncard_eq_one.1 h1
  have heS : e ∈ S := by
    have : e ∈ largeSlice n S i := by simp [heq]
    exact this.1
  have hU : UniqueInClass n S e := by
    refine ⟨heS, fun e' he'S hlab => ?_⟩
    have he' : e' ∈ largeSlice n S i :=
      ⟨he'S, by
        calc classLabel n e' = classLabel n e := hlab
          _ = classOfLarge i := by
              have : e ∈ largeSlice n S i := by simp [heq]
              exact this.2⟩
    simpa [heq] using he'
  have hchar := (isCyclic_N_iff (S := S)).1 hC
  rcases hchar.2 with ⟨_, hno⟩ | ⟨htip', _⟩
  · exact hno e heS hU
  · exact absurd htip' htip

/-- Without the tip, cyclicity means no large class is a singleton. -/
theorem isCyclic_no_tip_iff {n : Nat} {S : Set (Edge n)} (htip : tip n ∉ S) :
    FlatCyclic.IsCyclic (N n) S ↔ ∀ i : Fin 3, (largeSlice n S i).ncard ≠ 1 := by
  classical
  constructor
  · intro hC i
    exact largeSlice_ncard_ne_one_of_cyclic_no_tip hC htip
  · intro hslice
    rw [isCyclic_N_iff]
    refine ⟨subset_univ _, Or.inl ⟨htip, fun e heS hU => ?_⟩⟩
    cases e with
    | inl p =>
        have hi : (largeSlice n S p.1).ncard = 1 := by
          refine ncard_eq_one.2 ⟨Sum.inl p, Set.ext fun e' => ?_⟩
          simp only [largeSlice, mem_singleton_iff, mem_setOf_eq]
          constructor
          · intro ⟨he'S, hlab⟩
            exact hU.2 e' he'S hlab
          · rintro rfl
            exact ⟨heS, rfl⟩
        exact hslice p.1 hi
    | inr u =>
        cases u
        exact htip (by simpa [tip] using heS)

/-- With the tip, cyclicity means all three large classes are nonempty. -/
theorem isCyclic_with_tip_iff {n : Nat} {S : Set (Edge n)} (htip : tip n ∈ S) :
    FlatCyclic.IsCyclic (N n) S ↔ ∀ i : Fin 3, (largeSlice n S i).Nonempty := by
  classical
  have hlabels4 : (labels n S).ncard = 4 ↔ ∀ i : Fin 3, (largeSlice n S i).Nonempty := by
    constructor
    · intro h4 i
      by_contra hempty
      have hni : classOfLarge i ∉ labels n S := by
        intro ⟨e, heS, he⟩
        exact hempty ⟨e, heS, he⟩
      have hsub : labels n S ⊆ univ \ {classOfLarge i} := by
        intro ℓ hℓ
        obtain ⟨e, heS, rfl⟩ := (show ℓ ∈ classLabel n '' S from hℓ)
        exact ⟨mem_univ _, fun h => hni ⟨e, heS, h⟩⟩
      have : (labels n S).ncard ≤ 3 :=
        (ncard_le_ncard hsub (Set.toFinite _)).trans_eq (by
          rw [ncard_sdiff_singleton_of_mem (mem_univ _), ncard_univ, Nat.card_fin])
      omega
    · intro hall
      have h0 : (0 : Fin 4) ∈ labels n S := by
        obtain ⟨e, he⟩ := hall 0; exact ⟨e, he.1, he.2⟩
      have h1 : (1 : Fin 4) ∈ labels n S := by
        obtain ⟨e, he⟩ := hall 1; exact ⟨e, he.1, he.2⟩
      have h2 : (2 : Fin 4) ∈ labels n S := by
        obtain ⟨e, he⟩ := hall 2; exact ⟨e, he.1, he.2⟩
      have h3 : (3 : Fin 4) ∈ labels n S := tip_mem_iff_three_mem_labels.1 htip
      have : labels n S = univ := by
        ext ℓ
        refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
        fin_cases ℓ
        · exact h0
        · exact h1
        · exact h2
        · exact h3
      rw [this, ncard_univ, Nat.card_fin]
  constructor
  · intro hC
    exact hlabels4.1 ((isCyclic_N_iff (S := S)).1 hC |>.2.resolve_left
      (fun h => h.1 htip) |>.2)
  · intro hall
    exact (isCyclic_N_iff (S := S)).2 ⟨subset_univ _, Or.inr ⟨htip, hlabels4.2 hall⟩⟩

end DualModel

end ThetaNNNOne
