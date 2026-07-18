import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import ThetaNNNOne.DualCyclic
import ThetaNNNOne.DefectCount

/-!
# Slice encoding for cyclic sets of `N n`

Manuscript counting will identify:
* no-tip cyclic sets with triples of allowed class subsets (`(1+f)^3 = A`);
* tip cyclic sets with tip + triples of nonempty class subsets (`[y^{d+2}]g^3 = B`).

This file records the ground-set ↔ three-class Finset encoding and the
corresponding defect formulas.
-/

open Set

namespace ThetaNNNOne

namespace DualModel

/-! ## Slice encoding -/

/-- Indices occupied in large class `i` inside `S`. -/
noncomputable def sliceIndices (n : Nat) (S : Set (Edge n)) (i : Fin 3) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun j => Sum.inl (i, j) ∈ S

theorem mem_sliceIndices_iff {n : Nat} {S : Set (Edge n)} {i : Fin 3} {j : Fin n} :
    j ∈ sliceIndices n S i ↔ Sum.inl (i, j) ∈ S := by
  classical
  simp [sliceIndices]

theorem largeSlice_inl_iff {n : Nat} {S : Set (Edge n)} {i : Fin 3} {j : Fin n} :
    Sum.inl (i, j) ∈ largeSlice n S i ↔ Sum.inl (i, j) ∈ S := by
  simp [largeSlice, classLabel_inl]

private theorem largeSlice_eq_inl_image {n : Nat} (S : Set (Edge n)) (i : Fin 3) :
    largeSlice n S i =
      Sum.inl '' ((fun j : Fin n => (i, j)) '' (sliceIndices n S i : Set (Fin n))) := by
  ext e
  constructor
  · intro ⟨heS, hlab⟩
    cases e with
    | inl p =>
        obtain ⟨i0, j0⟩ := p
        have hi : i0 = i := by
          simpa [classLabel, classOfLarge, Fin.ext_iff] using hlab
        refine ⟨(i, j0), ⟨j0, ?_, rfl⟩, by simp [hi]⟩
        · exact mem_sliceIndices_iff.2 (by simpa [hi] using heS)
    | inr u =>
        cases u
        have : (3 : Fin 4) = classOfLarge i := by
          simpa [tip, classLabel] using hlab
        have : (3 : Nat) = i.val := by
          simpa [classOfLarge, Fin.ext_iff] using this
        exact (Nat.ne_of_lt i.isLt this.symm).elim
  · rintro ⟨p, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨mem_sliceIndices_iff.1 hj, by simp [classLabel_inl]⟩

theorem card_sliceIndices_eq_largeSlice_ncard {n : Nat} (S : Set (Edge n)) (i : Fin 3) :
    (sliceIndices n S i).card = (largeSlice n S i).ncard := by
  classical
  rw [largeSlice_eq_inl_image, ncard_image_of_injective _ Sum.inl_injective,
    ncard_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).2),
    ncard_eq_toFinset_card]
  simp

/-- Rebuild a ground-set subset from three class-index Finsets (no tip). -/
def fromSlices (n : Nat) (T : Fin 3 → Finset (Fin n)) : Set (Edge n) :=
  { e | ∃ i : Fin 3, ∃ j ∈ T i, e = Sum.inl (i, j) }

theorem tip_not_mem_fromSlices {n : Nat} (T : Fin 3 → Finset (Fin n)) :
    tip n ∉ fromSlices n T := by
  rintro ⟨i, j, _, h⟩
  exact Sum.inl_ne_inr h.symm

private theorem mem_fromSlices_inl {n : Nat} {T : Fin 3 → Finset (Fin n)}
    {i : Fin 3} {j : Fin n} :
    Sum.inl (i, j) ∈ fromSlices n T ↔ j ∈ T i := by
  simp only [fromSlices, mem_setOf_eq]
  constructor
  · rintro ⟨i', j', hj', heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Sum.inl.inj heq)
    exact hj'
  · intro hj
    exact ⟨i, j, hj, rfl⟩

theorem sliceIndices_fromSlices {n : Nat} (T : Fin 3 → Finset (Fin n)) (i : Fin 3) :
    sliceIndices n (fromSlices n T) i = T i := by
  classical
  ext j
  simp [mem_sliceIndices_iff, mem_fromSlices_inl]

theorem fromSlices_sliceIndices {n : Nat} {S : Set (Edge n)} (htip : tip n ∉ S) :
    fromSlices n (sliceIndices n S) = S := by
  ext e
  simp only [fromSlices, mem_setOf_eq, mem_sliceIndices_iff]
  constructor
  · rintro ⟨i, j, hj, rfl⟩; exact hj
  · intro he
    cases e with
    | inl p => exact ⟨p.1, p.2, he, rfl⟩
    | inr u =>
        cases u
        exact (htip (by simpa [tip] using he)).elim

/-- With tip adjoined to a no-tip assembly. -/
def fromSlicesWithTip (n : Nat) (T : Fin 3 → Finset (Fin n)) : Set (Edge n) :=
  insert (tip n) (fromSlices n T)

theorem tip_mem_fromSlicesWithTip {n : Nat} (T : Fin 3 → Finset (Fin n)) :
    tip n ∈ fromSlicesWithTip n T :=
  mem_insert _ _

theorem sliceIndices_fromSlicesWithTip {n : Nat} (T : Fin 3 → Finset (Fin n)) (i : Fin 3) :
    sliceIndices n (fromSlicesWithTip n T) i = T i := by
  classical
  ext j
  simp only [mem_sliceIndices_iff, fromSlicesWithTip, mem_insert_iff, mem_fromSlices_inl]
  constructor
  · rintro (h | hj)
    · exact (Sum.inl_ne_inr h).elim
    · exact hj
  · exact Or.inr

theorem fromSlicesWithTip_sliceIndices {n : Nat} {S : Set (Edge n)}
    (htip : tip n ∈ S) :
    fromSlicesWithTip n (sliceIndices n S) = S := by
  ext e
  simp only [fromSlicesWithTip, mem_insert_iff, fromSlices, mem_setOf_eq,
    mem_sliceIndices_iff]
  constructor
  · rintro (rfl | ⟨i, j, hj, rfl⟩)
    · exact htip
    · exact hj
  · intro he
    cases e with
    | inl p => exact Or.inr ⟨p.1, p.2, he, rfl⟩
    | inr u =>
        cases u
        exact Or.inl rfl

/-- Allowed triples: each class Finset has size ≠ 1. -/
def AllowedTriple (n : Nat) (T : Fin 3 → Finset (Fin n)) : Prop :=
  ∀ i : Fin 3, (T i).card ≠ 1

/-- Nonempty triples: each class Finset is nonempty. -/
def NonemptyTriple (n : Nat) (T : Fin 3 → Finset (Fin n)) : Prop :=
  ∀ i : Fin 3, (T i).Nonempty

theorem isCyclic_fromSlices_iff {n : Nat} (T : Fin 3 → Finset (Fin n)) :
    FlatCyclic.IsCyclic (N n) (fromSlices n T) ↔ AllowedTriple n T := by
  have htip := tip_not_mem_fromSlices T
  rw [isCyclic_no_tip_iff htip]
  constructor
  · intro h i
    have := h i
    rwa [← card_sliceIndices_eq_largeSlice_ncard, sliceIndices_fromSlices] at this
  · intro h i
    have := h i
    rwa [← card_sliceIndices_eq_largeSlice_ncard, sliceIndices_fromSlices]

theorem isCyclic_fromSlicesWithTip_iff {n : Nat} (T : Fin 3 → Finset (Fin n)) :
    FlatCyclic.IsCyclic (N n) (fromSlicesWithTip n T) ↔ NonemptyTriple n T := by
  have htip := tip_mem_fromSlicesWithTip T
  rw [isCyclic_with_tip_iff htip]
  constructor
  · intro h i
    have hne : (largeSlice n (fromSlicesWithTip n T) i).Nonempty := h i
    have hpos : 0 < (T i).card := by
      have := (ncard_pos (s := largeSlice n (fromSlicesWithTip n T) i)).2 hne
      rwa [← card_sliceIndices_eq_largeSlice_ncard, sliceIndices_fromSlicesWithTip] at this
    exact Finset.card_pos.mp hpos
  · intro h i
    have hpos : 0 < (largeSlice n (fromSlicesWithTip n T) i).ncard := by
      have := Finset.card_pos.mpr (h i)
      rwa [← sliceIndices_fromSlicesWithTip T i,
        card_sliceIndices_eq_largeSlice_ncard] at this
    exact (ncard_pos (s := largeSlice n (fromSlicesWithTip n T) i)).1 hpos

/-! ## Cardinality and defect via slices -/

/-- Canonical bijection between a no-tip assembly and the dependent sum of its
three class Finsets. -/
noncomputable def equivFromSlices (n : Nat) (T : Fin 3 → Finset (Fin n)) :
    fromSlices n T ≃ Σ i : Fin 3, T i :=
  Equiv.ofBijective
    (fun x =>
      match hx : x.1 with
      | Sum.inl (i, j) =>
          ⟨i, ⟨j, (mem_fromSlices_inl (T := T)).1 (by simpa [hx] using x.2)⟩⟩
      | Sum.inr _ =>
          False.elim (tip_not_mem_fromSlices T (by simpa [hx, tip] using x.2)))
    ⟨by
      intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
      apply Subtype.ext
      cases e₁ with
      | inl p₁ =>
          cases e₂ with
          | inl p₂ =>
              obtain ⟨i₁, j₁⟩ := p₁
              obtain ⟨i₂, j₂⟩ := p₂
              obtain ⟨hi, hj⟩ := Sigma.ext_iff.mp h
              simp only at hi hj
              subst hi
              have : j₁ = j₂ := Subtype.heq_iff_coe_eq (by simp) |>.mp hj
              simp [this]
          | inr _ =>
              exact (tip_not_mem_fromSlices T (by simpa [tip] using he₂)).elim
      | inr _ =>
          exact (tip_not_mem_fromSlices T (by simpa [tip] using he₁)).elim
    , by
      intro ⟨i, ⟨j, hj⟩⟩
      refine ⟨⟨Sum.inl (i, j), mem_fromSlices_inl.2 hj⟩, ?_⟩
      simp⟩

theorem ncard_fromSlices (n : Nat) (T : Fin 3 → Finset (Fin n)) :
    (fromSlices n T).ncard =
      (T 0).card + (T 1).card + (T 2).card := by
  classical
  have hcard :
      (fromSlices n T).ncard = ∑ i : Fin 3, (T i).card := by
    have : (fromSlices n T).ncard = Fintype.card (Σ i : Fin 3, T i) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (equivFromSlices n T)
    rw [this, Fintype.card_sigma]
    congr 1
    ext i
    exact Fintype.card_coe (T i)
  rw [hcard]
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ac_rfl
theorem ncard_fromSlicesWithTip (n : Nat) (T : Fin 3 → Finset (Fin n)) :
    (fromSlicesWithTip n T).ncard =
      1 + (T 0).card + (T 1).card + (T 2).card := by
  classical
  have hnot : tip n ∉ fromSlices n T := tip_not_mem_fromSlices T
  rw [fromSlicesWithTip, ncard_insert_of_notMem hnot, ncard_fromSlices]
  omega

private theorem classOfLarge_mem_labels_fromSlices_iff
    {n : Nat} (T : Fin 3 → Finset (Fin n)) (i : Fin 3) :
    classOfLarge i ∈ labels n (fromSlices n T) ↔ (T i).Nonempty := by
  constructor
  · rintro ⟨e, he, heq⟩
    obtain ⟨i', j, hj, rfl⟩ := he
    have : i' = i := classOfLarge_injective (by simpa [classLabel_inl] using heq)
    subst this
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨Sum.inl (i, j), mem_fromSlices_inl.2 hj, by simp [classLabel_inl]⟩

private theorem labels_fromSlices_eq_image
    {n : Nat} (T : Fin 3 → Finset (Fin n)) :
    labels n (fromSlices n T) =
      classOfLarge '' {i : Fin 3 | (T i).Nonempty} := by
  ext ℓ
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨i, j, hj, rfl⟩ := he
    exact ⟨i, ⟨j, hj⟩, rfl⟩
  · rintro ⟨i, hne, rfl⟩
    exact (classOfLarge_mem_labels_fromSlices_iff T i).2 hne

private theorem ncard_fin3_indicator (P : Fin 3 → Prop) [DecidablePred P] :
    ({i : Fin 3 | P i}).ncard =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) + (if P 2 then 1 else 0) := by
  classical
  have hcard : ({i : Fin 3 | P i}).ncard = (Finset.univ.filter P).card := by
    rw [ncard_eq_toFinset_card]
    congr 1
    ext i; simp
  rw [hcard]
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2 <;>
    simp [huniv, h0, h1, h2, Finset.filter_insert, Finset.filter_singleton,
      Finset.card_insert_of_notMem, Finset.card_singleton, Finset.card_empty] <;>
      decide

private theorem labels_ncard_fromSlices (n : Nat) (T : Fin 3 → Finset (Fin n)) :
    (labels n (fromSlices n T)).ncard =
      (if (T 0).Nonempty then 1 else 0) +
        (if (T 1).Nonempty then 1 else 0) +
          (if (T 2).Nonempty then 1 else 0) := by
  classical
  rw [labels_fromSlices_eq_image,
    ncard_image_of_injective _ classOfLarge_injective,
    ncard_fin3_indicator]

theorem subsetDefect_eq_card_sub_indicator {n : Nat} (T : Finset (Fin n)) :
    subsetDefect (n := n) T = T.card - if T.Nonempty then 1 else 0 := by
  unfold subsetDefect
  by_cases h0 : T.card = 0
  · have : ¬ T.Nonempty := by
      rw [Finset.card_eq_zero] at h0
      simp [h0]
    simp [h0, this]
  · have hne : T.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
    rw [if_neg h0]
    simp [hne]

/-- Defect of an assembled no-tip set is the sum of the three subset-defects. -/
theorem defect_fromSlices (n : Nat) (T : Fin 3 → Finset (Fin n)) :
    FlatCyclic.defect (N n) (fromSlices n T) =
      ↑(subsetDefect (n := n) (T 0) + subsetDefect (n := n) (T 1) +
          subsetDefect (n := n) (T 2)) := by
  have htip := tip_not_mem_fromSlices T
  have hle := labels_ncard_le_three_of_tip_not_mem htip
  rw [defect_eq_ncard_sub_labels _ hle, ncard_fromSlices, labels_ncard_fromSlices]
  simp only [subsetDefect_eq_card_sub_indicator]
  have h0 : (if (T 0).Nonempty then 1 else 0) ≤ (T 0).card := by
    by_cases h : (T 0).Nonempty
    · simpa [h] using Finset.one_le_card.mpr h
    · simp [h]
  have h1 : (if (T 1).Nonempty then 1 else 0) ≤ (T 1).card := by
    by_cases h : (T 1).Nonempty
    · simpa [h] using Finset.one_le_card.mpr h
    · simp [h]
  have h2 : (if (T 2).Nonempty then 1 else 0) ≤ (T 2).card := by
    by_cases h : (T 2).Nonempty
    · simpa [h] using Finset.one_le_card.mpr h
    · simp [h]
  have hcalc :
      (T 0).card + (T 1).card + (T 2).card -
          ((if (T 0).Nonempty then 1 else 0) + (if (T 1).Nonempty then 1 else 0) +
            (if (T 2).Nonempty then 1 else 0)) =
        ((T 0).card - if (T 0).Nonempty then 1 else 0) +
          ((T 1).card - if (T 1).Nonempty then 1 else 0) +
            ((T 2).card - if (T 2).Nonempty then 1 else 0) := by omega
  rw [← ENat.coe_sub]
  exact congrArg Nat.cast hcalc

/-- With a nonempty triple, tip-assembly defect is `|T₀|+|T₁|+|T₂|-2`. -/
theorem defect_fromSlicesWithTip (n : Nat) (T : Fin 3 → Finset (Fin n))
    (hN : NonemptyTriple n T) :
    FlatCyclic.defect (N n) (fromSlicesWithTip n T) =
      ↑((T 0).card + (T 1).card + (T 2).card - 2) := by
  have hC : FlatCyclic.IsCyclic (N n) (fromSlicesWithTip n T) :=
    (isCyclic_fromSlicesWithTip_iff T).2 hN
  have htip := tip_mem_fromSlicesWithTip T
  have h4 : (labels n (fromSlicesWithTip n T)).ncard = 4 :=
    ((isCyclic_N_iff (S := fromSlicesWithTip n T)).1 hC).2.resolve_left
      (fun h => h.1 htip) |>.2
  rw [defect_of_full_labels h4, ncard_fromSlicesWithTip]
  have hpos0 : 1 ≤ (T 0).card := Finset.one_le_card.mpr (hN 0)
  have hpos1 : 1 ≤ (T 1).card := Finset.one_le_card.mpr (hN 1)
  have hpos2 : 1 ≤ (T 2).card := Finset.one_le_card.mpr (hN 2)
  have hcalc :
      1 + (T 0).card + (T 1).card + (T 2).card - 3 =
        (T 0).card + (T 1).card + (T 2).card - 2 := by omega
  have : (↑(1 + (T 0).card + (T 1).card + (T 2).card) : ℕ∞) - 3 =
      ↑((T 0).card + (T 1).card + (T 2).card - 2) := by
    rw [show (3 : ℕ∞) = ↑(3 : Nat) from rfl, ← ENat.coe_sub]
    exact congrArg Nat.cast hcalc
  exact this

/-! ## Equivalences toward defect counting -/

/-- Total subset-defect of an allowed triple. -/
def allowedDefect {n : Nat} (T : Fin 3 → Finset (Fin n)) : Nat :=
  subsetDefect (n := n) (T 0) + subsetDefect (n := n) (T 1) +
    subsetDefect (n := n) (T 2)

/-- Total cardinality of a nonempty triple. -/
def tipCardSum {n : Nat} (T : Fin 3 → Finset (Fin n)) : Nat :=
  (T 0).card + (T 1).card + (T 2).card

theorem defect_fromSlices_eq_allowedDefect (n : Nat) (T : Fin 3 → Finset (Fin n)) :
    FlatCyclic.defect (N n) (fromSlices n T) = ↑(allowedDefect T) :=
  defect_fromSlices n T

theorem defect_fromSlicesWithTip_eq_tipCardSum_sub_two
    (n : Nat) (T : Fin 3 → Finset (Fin n)) (hN : NonemptyTriple n T) :
    FlatCyclic.defect (N n) (fromSlicesWithTip n T) = ↑(tipCardSum T - 2) := by
  simpa [tipCardSum] using defect_fromSlicesWithTip n T hN

/-- No-tip cyclic sets of defect `d` correspond to allowed triples of total
subset-defect `d`. -/
noncomputable def equivNoTipCyclic (n d : Nat) :
    { S : Set (Edge n) //
        FlatCyclic.IsCyclic (N n) S ∧ tip n ∉ S ∧
          FlatCyclic.defect (N n) S = ↑d } ≃
      { T : Fin 3 → Finset (Fin n) // AllowedTriple n T ∧ allowedDefect T = d } where
  toFun := fun ⟨S, hC, htip, hdef⟩ =>
    ⟨sliceIndices n S, by
      have hA : AllowedTriple n (sliceIndices n S) := by
        intro i
        have := (isCyclic_no_tip_iff htip).1 hC i
        rwa [← card_sliceIndices_eq_largeSlice_ncard] at this
      refine ⟨hA, ?_⟩
      have := defect_fromSlices_eq_allowedDefect n (sliceIndices n S)
      rw [fromSlices_sliceIndices htip] at this
      exact Nat.cast_injective (this.symm.trans hdef)⟩
  invFun := fun ⟨T, hA, hdef⟩ =>
    ⟨fromSlices n T, (isCyclic_fromSlices_iff T).2 hA, tip_not_mem_fromSlices T, by
      rw [defect_fromSlices_eq_allowedDefect, hdef]⟩
  left_inv := fun ⟨S, _, htip, _⟩ => by
    apply Subtype.ext
    exact fromSlices_sliceIndices htip
  right_inv := fun ⟨T, _, _⟩ => by
    apply Subtype.ext
    funext i
    exact sliceIndices_fromSlices T i

/-- Tip cyclic sets of defect `d` correspond to nonempty triples of total
cardinality `d+2`. -/
noncomputable def equivWithTipCyclic (n d : Nat) :
    { S : Set (Edge n) //
        FlatCyclic.IsCyclic (N n) S ∧ tip n ∈ S ∧
          FlatCyclic.defect (N n) S = ↑d } ≃
      { T : Fin 3 → Finset (Fin n) // NonemptyTriple n T ∧ tipCardSum T = d + 2 } where
  toFun := fun ⟨S, hC, htip, hdef⟩ =>
    ⟨sliceIndices n S, by
      have hN : NonemptyTriple n (sliceIndices n S) := by
        intro i
        have := (isCyclic_with_tip_iff htip).1 hC i
        have hpos : 0 < (sliceIndices n S i).card := by
          rwa [card_sliceIndices_eq_largeSlice_ncard, ncard_pos]
        exact Finset.card_pos.mp hpos
      refine ⟨hN, ?_⟩
      have hdef' := defect_fromSlicesWithTip_eq_tipCardSum_sub_two n (sliceIndices n S) hN
      rw [fromSlicesWithTip_sliceIndices htip] at hdef'
      have : tipCardSum (sliceIndices n S) - 2 = d :=
        Nat.cast_injective (hdef'.symm.trans hdef)
      have hge : 2 ≤ tipCardSum (sliceIndices n S) := by
        have h0 := Finset.one_le_card.mpr (hN 0)
        have h1 := Finset.one_le_card.mpr (hN 1)
        have h2 := Finset.one_le_card.mpr (hN 2)
        simp only [tipCardSum]
        omega
      omega⟩
  invFun := fun ⟨T, hN, hsum⟩ =>
    ⟨fromSlicesWithTip n T, (isCyclic_fromSlicesWithTip_iff T).2 hN,
      tip_mem_fromSlicesWithTip T, by
        rw [defect_fromSlicesWithTip_eq_tipCardSum_sub_two n T hN, hsum]
        simp⟩
  left_inv := fun ⟨S, _, htip, _⟩ => by
    apply Subtype.ext
    exact fromSlicesWithTip_sliceIndices htip
  right_inv := fun ⟨T, _, _⟩ => by
    apply Subtype.ext
    funext i
    exact sliceIndices_fromSlicesWithTip T i

end DualModel

end ThetaNNNOne
