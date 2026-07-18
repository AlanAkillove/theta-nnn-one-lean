import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.SetTheory.Cardinal.Finite
import ThetaNNNOne.DualCyclic
import ThetaNNNOne.TailConvolution

/-!
# Defect-count bridge toward `hCoeff`

Manuscript generating-function atoms:
* `1+f` counts allowed large-class subsets (empty or size `≥ 2`);
* `g` counts nonempty large-class subsets.

This file defines those sequences, proves the single-class cardinalities, and
records `defectCount (N n) 0 = hCoeff n 0`.
-/

open Set

namespace ThetaNNNOne

namespace DualModel

/-! ## Coefficient forms of `1+f` and `g` -/

/-- Coefficients of `1 + f(y)`. -/
def onePlusF (n k : Nat) : Nat :=
  if k = 0 then 1 else fCoeff n k

/-- Coefficients of `g(y) = (1+y)^n - 1`. -/
def gCoeff (n k : Nat) : Nat :=
  if k = 0 then 0 else Nat.choose n k

@[simp] theorem onePlusF_zero (n : Nat) : onePlusF n 0 = 1 := by
  simp [onePlusF]

@[simp] theorem onePlusF_succ (n k : Nat) : onePlusF n (k + 1) = fCoeff n (k + 1) := by
  simp [onePlusF]

@[simp] theorem gCoeff_zero (n : Nat) : gCoeff n 0 = 0 := by
  simp [gCoeff]

@[simp] theorem gCoeff_succ (n k : Nat) : gCoeff n (k + 1) = Nat.choose n (k + 1) := by
  simp [gCoeff]

theorem onePlusF_eq_indicator_add_fCoeff (n k : Nat) :
    onePlusF n k = (if k = 0 then 1 else 0) + fCoeff n k := by
  by_cases hk : k = 0 <;> simp [onePlusF, fCoeff, hk]

theorem gCoeff_eq_choose {n k : Nat} (hk : k ≠ 0) :
    gCoeff n k = Nat.choose n k := by
  simp [gCoeff, hk]

/-- Manuscript identity `g(y) = y(n + f(y))` on coefficients. -/
theorem gCoeff_succ_eq (n k : Nat) :
    gCoeff n (k + 1) = (if k = 0 then n else 0) + fCoeff n k := by
  cases k with
  | zero => simp [gCoeff, fCoeff, Nat.choose_one_right]
  | succ k => simp [gCoeff, fCoeff, a]

/-- Triple convolution `[y^d] x(y)^3`. -/
def tripleConvolution (x : Nat → Nat) (d : Nat) : Nat :=
  coefficientConvolution x (coefficientConvolution x x) d

/-! ## Single-class subset counts -/

/-- Defect of one large-class subset: `0` if empty, `|T|-1` if `|T|≥2`. -/
def subsetDefect {n : Nat} (T : Finset (Fin n)) : Nat :=
  if T.card = 0 then 0 else T.card - 1

private theorem allowed_iff_card_succ {n d : Nat} (hd : d ≠ 0) (T : Finset (Fin n)) :
    (T.card ≠ 1 ∧ subsetDefect (n := n) T = d) ↔ T.card = d + 1 := by
  constructor
  · intro ⟨hne1, hdef⟩
    unfold subsetDefect at hdef
    have hne0 : T.card ≠ 0 := by
      intro h0; simp [h0] at hdef; exact hd hdef.symm
    simp [hne0] at hdef
    omega
  · intro hcard
    refine ⟨by omega, ?_⟩
    unfold subsetDefect
    simp only [hcard, Nat.succ_ne_zero, ite_false]
    omega

/-- Allowed subsets (no singleton) of defect `d` number `onePlusF n d`. -/
theorem card_allowed_eq_onePlusF (n d : Nat) :
    Nat.card { T : Finset (Fin n) // T.card ≠ 1 ∧ subsetDefect (n := n) T = d } =
      onePlusF n d := by
  classical
  by_cases hd : d = 0
  · subst hd
    let emptyT : { T : Finset (Fin n) // T.card ≠ 1 ∧ subsetDefect (n := n) T = 0 } :=
      ⟨∅, by simp [subsetDefect]⟩
    have huniq :
        ∀ T : { T : Finset (Fin n) // T.card ≠ 1 ∧ subsetDefect (n := n) T = 0 },
          T = emptyT := by
      intro ⟨T, _, hdef⟩
      apply Subtype.ext
      have : T.card = 0 := by
        unfold subsetDefect at hdef
        split_ifs at hdef with h0
        · exact h0
        · omega
      exact Finset.card_eq_zero.mp this
    haveI : Unique
        { T : Finset (Fin n) // T.card ≠ 1 ∧ subsetDefect (n := n) T = 0 } :=
      ⟨⟨emptyT⟩, huniq⟩
    simp [onePlusF]
  · rw [show onePlusF n d = Nat.choose n (d + 1) by simp [onePlusF, hd, fCoeff, a],
      Nat.card_congr (Equiv.subtypeEquivRight (allowed_iff_card_succ hd)),
      Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin]

private theorem nonempty_card_iff {n d : Nat} (hd : d ≠ 0) (T : Finset (Fin n)) :
    (T.Nonempty ∧ T.card = d) ↔ T.card = d := by
  constructor
  · exact And.right
  · intro h
    exact ⟨Finset.card_pos.mp (by omega), h⟩

/-- Nonempty subsets of size `d` number `gCoeff n d`. -/
theorem card_nonempty_eq_gCoeff (n d : Nat) :
    Nat.card { T : Finset (Fin n) // T.Nonempty ∧ T.card = d } = gCoeff n d := by
  classical
  by_cases hd : d = 0
  · subst hd
    haveI : IsEmpty { T : Finset (Fin n) // T.Nonempty ∧ T.card = 0 } :=
      ⟨fun ⟨T, hne, h0⟩ => by
        rw [Finset.card_eq_zero.mp h0] at hne
        exact Finset.not_nonempty_empty hne⟩
    rw [gCoeff_zero, Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  · rw [gCoeff_eq_choose hd,
      Nat.card_congr (Equiv.subtypeEquivRight (nonempty_card_iff hd)),
      Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin]

/-! ## Base case `d = 0` -/

theorem defectCount_zero_eq (n : Nat) :
    FlatCyclic.defectCount (N n) 0 = hCoeff n 0 := by
  classical
  rw [hCoeff_zero]
  let emptyS : { S : Set (Edge n) //
      FlatCyclic.IsCyclic (N n) S ∧ FlatCyclic.defect (N n) S = 0 } :=
    ⟨∅, isCyclic_empty n, defect_empty n⟩
  have huniq :
      ∀ S : { S : Set (Edge n) //
          FlatCyclic.IsCyclic (N n) S ∧ FlatCyclic.defect (N n) S = 0 },
        S = emptyS := by
    intro ⟨S, hC, hdef⟩
    apply Subtype.ext
    by_cases htip : tip n ∈ S
    · -- tip present ⇒ `#labels = 4 ≤ |S|`, but defect `|S|-3 = 0` ⇒ `|S| ≤ 3`
      have h4 : (labels n S).ncard = 4 :=
        ((isCyclic_N_iff (S := S)).1 hC).2.resolve_left (fun h => h.1 htip) |>.2
      have hfin : S.Finite := (N_finite n).ground_finite.subset fun _ _ => mem_univ _
      have hSge : 4 ≤ S.ncard := by
        have himg : (labels n S).ncard ≤ S.ncard := by
          simpa [labels] using ncard_image_le (f := classLabel n) hfin
        omega
      have := (defect_of_full_labels h4).symm.trans hdef
      have hleS : (S.ncard : ℕ∞) ≤ 3 := tsub_eq_zero_iff_le.1 this
      have : S.ncard ≤ 3 := by exact_mod_cast hleS
      omega
    · -- tip absent: defect 0 ⇒ `|S| = #labels`, so every occupied class is a singleton,
      -- contradicting cyclicity unless `S = ∅`
      have hle := labels_ncard_le_three_of_tip_not_mem htip
      have hfin : S.Finite := (N_finite n).ground_finite.subset fun _ _ => mem_univ _
      have := (defect_eq_ncard_sub_labels S hle).symm.trans hdef
      have hleS : (S.ncard : ℕ∞) ≤ (labels n S).ncard := tsub_eq_zero_iff_le.1 this
      have hcard_le : S.ncard ≤ (labels n S).ncard := by exact_mod_cast hleS
      have hcard_ge : (labels n S).ncard ≤ S.ncard := by
        simpa [labels] using ncard_image_le (f := classLabel n) hfin
      have hEq : S.ncard = (labels n S).ncard := le_antisymm hcard_le hcard_ge
      by_contra hne
      obtain ⟨e, heS⟩ := nonempty_iff_ne_empty.2 hne
      have hinj : InjOn (classLabel n) S :=
        injOn_of_ncard_image_eq (by simpa [labels] using hEq.symm) hfin
      have hU : UniqueInClass n S e :=
        ⟨heS, fun e' he'S hlab => hinj he'S heS hlab⟩
      have hchar := (isCyclic_N_iff (S := S)).1 hC
      rcases hchar.2 with ⟨_, hno⟩ | ⟨htip', _⟩
      · exact hno e heS hU
      · exact htip htip'
  haveI : Unique { S : Set (Edge n) //
      FlatCyclic.IsCyclic (N n) S ∧ FlatCyclic.defect (N n) S = 0 } :=
    ⟨⟨emptyS⟩, huniq⟩
  simp [FlatCyclic.defectCount]

end DualModel

end ThetaNNNOne
