import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import ThetaNNNOne.DefectTriple
import ThetaNNNOne.GeneratingFunction

/-!
# Completing `defectMatchesCoeff`

Assembles:
* no-tip cyclic counts = allowed-triple counts = `(1+f)^3 = A`;
* tip cyclic counts = nonempty-triple counts = `[y^{d+2}]g^3 = B`;
* hence `defectCount (N n) d = hCoeff n d` for `n ≥ 1`.
-/

open Set BigOperators

namespace ThetaNNNOne

namespace DualModel

/-! ## List convolution ↔ Fin sums -/

private theorem list_sum_range_eq_fin_sum (q : Nat) (f : Nat → Nat) :
    ((List.range (q + 1)).map f).sum = ∑ i : Fin (q + 1), f i.val := by
  induction q with
  | zero =>
      simp [List.range_one, Finset.univ_unique, Fin.default_eq_zero]
  | succ q ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [Fin.sum_univ_castSucc, ih]
      rfl

private theorem coefficientConvolution_eq_fin_sum (x y : Nat → Nat) (q : Nat) :
    coefficientConvolution x y q =
      ∑ i : Fin (q + 1), x i.val * y (q - i.val) := by
  unfold coefficientConvolution
  simpa using list_sum_range_eq_fin_sum q (fun i => x i * y (q - i))

private theorem tripleConvolution_eq_fin_sum (x : Nat → Nat) (d : Nat) :
    tripleConvolution x d =
      ∑ a : Fin (d + 1),
        ∑ b : Fin (d + 1 - a.val),
          x a.val * x b.val * x (d - a.val - b.val) := by
  unfold tripleConvolution
  rw [coefficientConvolution_eq_fin_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have heq : d - a.val + 1 = d + 1 - a.val := by omega
  have hinner := coefficientConvolution_eq_fin_sum x x (d - a.val)
  -- Reindex the inner Fin-sum along `heq`, then factor out `x a`.
  have hsum :
      ∑ b : Fin (d - a.val + 1), x b.val * x (d - a.val - b.val) =
        ∑ b : Fin (d + 1 - a.val), x b.val * x (d - a.val - b.val) := by
    refine Fintype.sum_equiv (finCongr heq)
      (fun b => x b.val * x (d - a.val - b.val))
      (fun b => x b.val * x (d - a.val - b.val)) ?_
    intro b
    simp [finCongr_apply]
  calc
    x a.val * coefficientConvolution x x (d - a.val) =
        x a.val *
          ∑ b : Fin (d - a.val + 1), x b.val * x (d - a.val - b.val) := by
      rw [hinner]
    _ = x a.val *
          ∑ b : Fin (d + 1 - a.val), x b.val * x (d - a.val - b.val) := by
      rw [hsum]
    _ = ∑ b : Fin (d + 1 - a.val),
          x a.val * (x b.val * x (d - a.val - b.val)) := by
      rw [Finset.mul_sum]
    _ = ∑ b : Fin (d + 1 - a.val),
          x a.val * x b.val * x (d - a.val - b.val) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      ring

/-! ## Allowed / nonempty fibers -/

abbrev AllowedFiber (n a b c : Nat) : Type :=
  { T0 : Finset (Fin n) // T0.card ≠ 1 ∧ subsetDefect (n := n) T0 = a } ×
    { T1 : Finset (Fin n) // T1.card ≠ 1 ∧ subsetDefect (n := n) T1 = b } ×
      { T2 : Finset (Fin n) // T2.card ≠ 1 ∧ subsetDefect (n := n) T2 = c }

abbrev NonemptyFiber (n a b c : Nat) : Type :=
  { T0 : Finset (Fin n) // T0.Nonempty ∧ T0.card = a } ×
    { T1 : Finset (Fin n) // T1.Nonempty ∧ T1.card = b } ×
      { T2 : Finset (Fin n) // T2.Nonempty ∧ T2.card = c }

theorem card_AllowedFiber (n a b c : Nat) :
    Nat.card (AllowedFiber n a b c) =
      onePlusF n a * onePlusF n b * onePlusF n c := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod]
  rw [← Nat.card_eq_fintype_card, card_allowed_eq_onePlusF]
  rw [← Nat.card_eq_fintype_card, card_allowed_eq_onePlusF]
  rw [← Nat.card_eq_fintype_card, card_allowed_eq_onePlusF]
  ring

theorem card_NonemptyFiber (n a b c : Nat) :
    Nat.card (NonemptyFiber n a b c) =
      gCoeff n a * gCoeff n b * gCoeff n c := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod]
  rw [← Nat.card_eq_fintype_card, card_nonempty_eq_gCoeff]
  rw [← Nat.card_eq_fintype_card, card_nonempty_eq_gCoeff]
  rw [← Nat.card_eq_fintype_card, card_nonempty_eq_gCoeff]
  ring

/-! ## Triples ↔ fibers

Index first by plain `Nat` triples (`Σ'`), so round-trips are `subst`-friendly;
then reindex to the nested `Fin` sigma used by `tripleConvolution_eq_fin_sum`.
-/

abbrev AllowedTripleFiberNat (n d : Nat) : Type :=
  Σ' (a : Nat) (b : Nat) (c : Nat) (_h : a + b + c = d), AllowedFiber n a b c

abbrev NonemptyTripleFiberNat (n m : Nat) : Type :=
  Σ' (a : Nat) (b : Nat) (c : Nat) (_h : a + b + c = m), NonemptyFiber n a b c

noncomputable def equivAllowedTripleFiberNat (n d : Nat) :
    { T : Fin 3 → Finset (Fin n) // AllowedTriple n T ∧ allowedDefect T = d } ≃
      AllowedTripleFiberNat n d where
  toFun x :=
    ⟨subsetDefect (n := n) (x.1 0), subsetDefect (n := n) (x.1 1),
      subsetDefect (n := n) (x.1 2), by simpa [allowedDefect] using x.2.2,
      ⟨⟨x.1 0, x.2.1 0, rfl⟩, ⟨x.1 1, x.2.1 1, rfl⟩, ⟨x.1 2, x.2.1 2, rfl⟩⟩⟩
  invFun
    | ⟨_a, _b, _c, hsum, ⟨T0, T1, T2⟩⟩ =>
      ⟨![T0.1, T1.1, T2.1],
        ⟨fun i => by fin_cases i <;> [exact T0.2.1; exact T1.2.1; exact T2.2.1],
          by
            change subsetDefect (n := n) T0.1 + subsetDefect (n := n) T1.1 +
                subsetDefect (n := n) T2.1 = d
            rw [T0.2.2, T1.2.2, T2.2.2]; exact hsum⟩⟩
  left_inv := fun x => by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv := fun z => by
    rcases z with ⟨a, b, c, hsum, ⟨⟨T0, hA0, hd0⟩, ⟨T1, hA1, hd1⟩, ⟨T2, hA2, hd2⟩⟩⟩
    dsimp
    subst hd0; subst hd1; subst hd2
    rfl

noncomputable def equivNonemptyTripleFiberNat (n m : Nat) :
    { T : Fin 3 → Finset (Fin n) // NonemptyTriple n T ∧ tipCardSum T = m } ≃
      NonemptyTripleFiberNat n m where
  toFun x :=
    ⟨(x.1 0).card, (x.1 1).card, (x.1 2).card, by simpa [tipCardSum] using x.2.2,
      ⟨⟨x.1 0, x.2.1 0, rfl⟩, ⟨x.1 1, x.2.1 1, rfl⟩, ⟨x.1 2, x.2.1 2, rfl⟩⟩⟩
  invFun
    | ⟨_a, _b, _c, hsum, ⟨T0, T1, T2⟩⟩ =>
      ⟨![T0.1, T1.1, T2.1],
        ⟨fun i => by fin_cases i <;> [exact T0.2.1; exact T1.2.1; exact T2.2.1],
          by
            change T0.1.card + T1.1.card + T2.1.card = m
            rw [T0.2.2, T1.2.2, T2.2.2]; exact hsum⟩⟩
  left_inv := fun x => by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv := fun z => by
    rcases z with ⟨a, b, c, hsum, ⟨⟨T0, hN0, hd0⟩, ⟨T1, hN1, hd1⟩, ⟨T2, hN2, hd2⟩⟩⟩
    dsimp
    subst hd0; subst hd1; subst hd2
    rfl

noncomputable def equivAllowedFiberNatFin (n d : Nat) :
    AllowedTripleFiberNat n d ≃
      Σ (a : Fin (d + 1)) (b : Fin (d + 1 - a.val)),
        AllowedFiber n a.val b.val (d - a.val - b.val) where
  toFun z := by
    rcases z with ⟨a, b, c, hsum, fib⟩
    have hab : a + b ≤ d := by omega
    have hc : c = d - a - b := by omega
    subst hc
    have ha : a < d + 1 := by omega
    have hb : b < d + 1 - a := by omega
    exact ⟨⟨a, ha⟩, ⟨⟨b, hb⟩, fib⟩⟩
  invFun z := by
    rcases z with ⟨aFin, bFin, fib⟩
    refine ⟨aFin.val, bFin.val, d - aFin.val - bFin.val, ?_, fib⟩
    have ha := aFin.isLt
    have hb := bFin.isLt
    have : aFin.val + bFin.val ≤ d := by omega
    omega
  left_inv := fun z => by
    rcases z with ⟨a, b, c, hsum, fib⟩
    have hab : a + b ≤ d := by omega
    have hc : c = d - a - b := by omega
    subst hc
    rfl
  right_inv := fun z => by
    rcases z with ⟨aFin, bFin, fib⟩
    rfl

noncomputable def equivNonemptyFiberNatFin (n m : Nat) :
    NonemptyTripleFiberNat n m ≃
      Σ (a : Fin (m + 1)) (b : Fin (m + 1 - a.val)),
        NonemptyFiber n a.val b.val (m - a.val - b.val) where
  toFun z := by
    rcases z with ⟨a, b, c, hsum, fib⟩
    have hab : a + b ≤ m := by omega
    have hc : c = m - a - b := by omega
    subst hc
    have ha : a < m + 1 := by omega
    have hb : b < m + 1 - a := by omega
    exact ⟨⟨a, ha⟩, ⟨⟨b, hb⟩, fib⟩⟩
  invFun z := by
    rcases z with ⟨aFin, bFin, fib⟩
    refine ⟨aFin.val, bFin.val, m - aFin.val - bFin.val, ?_, fib⟩
    have ha := aFin.isLt
    have hb := bFin.isLt
    have : aFin.val + bFin.val ≤ m := by omega
    omega
  left_inv := fun z => by
    rcases z with ⟨a, b, c, hsum, fib⟩
    have hab : a + b ≤ m := by omega
    have hc : c = m - a - b := by omega
    subst hc
    rfl
  right_inv := fun z => by
    rcases z with ⟨aFin, bFin, fib⟩
    rfl

noncomputable def equivAllowedTripleFiber (n d : Nat) :
    { T : Fin 3 → Finset (Fin n) // AllowedTriple n T ∧ allowedDefect T = d } ≃
      Σ (a : Fin (d + 1)) (b : Fin (d + 1 - a.val)),
        AllowedFiber n a.val b.val (d - a.val - b.val) :=
  (equivAllowedTripleFiberNat n d).trans (equivAllowedFiberNatFin n d)

noncomputable def equivNonemptyTripleFiber (n m : Nat) :
    { T : Fin 3 → Finset (Fin n) // NonemptyTriple n T ∧ tipCardSum T = m } ≃
      Σ (a : Fin (m + 1)) (b : Fin (m + 1 - a.val)),
        NonemptyFiber n a.val b.val (m - a.val - b.val) :=
  (equivNonemptyTripleFiberNat n m).trans (equivNonemptyFiberNatFin n m)/-! ## Triple counts = convolutions -/

theorem card_allowed_triples_eq (n d : Nat) :
    Nat.card { T : Fin 3 → Finset (Fin n) //
        AllowedTriple n T ∧ allowedDefect T = d } =
      tripleConvolution (onePlusF n) d := by
  classical
  rw [Nat.card_congr (equivAllowedTripleFiber n d), Nat.card_sigma]
  simp_rw [Nat.card_sigma, card_AllowedFiber]
  exact (tripleConvolution_eq_fin_sum (onePlusF n) d).symm

theorem card_nonempty_triples_eq (n m : Nat) :
    Nat.card { T : Fin 3 → Finset (Fin n) //
        NonemptyTriple n T ∧ tipCardSum T = m } =
      tripleConvolution (gCoeff n) m := by
  classical
  rw [Nat.card_congr (equivNonemptyTripleFiber n m), Nat.card_sigma]
  simp_rw [Nat.card_sigma, card_NonemptyFiber]
  exact (tripleConvolution_eq_fin_sum (gCoeff n) m).symm

/-! ## Split `defectCount` by tip membership -/

private noncomputable def equivDefectSplit (n d : Nat) :
    { S : Set (Edge n) //
        FlatCyclic.IsCyclic (N n) S ∧ FlatCyclic.defect (N n) S = ↑d } ≃
      { S : Set (Edge n) //
          FlatCyclic.IsCyclic (N n) S ∧ tip n ∉ S ∧
            FlatCyclic.defect (N n) S = ↑d } ⊕
        { S : Set (Edge n) //
            FlatCyclic.IsCyclic (N n) S ∧ tip n ∈ S ∧
              FlatCyclic.defect (N n) S = ↑d } where
  toFun := fun ⟨S, hC, hdef⟩ => by
    classical
    exact if htip : tip n ∈ S then
      Sum.inr ⟨S, hC, htip, hdef⟩
    else
      Sum.inl ⟨S, hC, htip, hdef⟩
  invFun := fun
    | Sum.inl ⟨S, hC, _, hdef⟩ => ⟨S, hC, hdef⟩
    | Sum.inr ⟨S, hC, _, hdef⟩ => ⟨S, hC, hdef⟩
  left_inv := fun ⟨S, hC, hdef⟩ => by
    classical
    by_cases htip : tip n ∈ S <;> simp [htip]
  right_inv := fun z => by
    classical
    match z with
    | Sum.inl ⟨S, hC, htip, hdef⟩ => simp [htip]
    | Sum.inr ⟨S, hC, htip, hdef⟩ => simp [htip]

theorem defectCount_eq_noTip_add_withTip (n d : Nat) :
    FlatCyclic.defectCount (N n) ↑d =
      Nat.card { S : Set (Edge n) //
          FlatCyclic.IsCyclic (N n) S ∧ tip n ∉ S ∧
            FlatCyclic.defect (N n) S = ↑d } +
        Nat.card { S : Set (Edge n) //
            FlatCyclic.IsCyclic (N n) S ∧ tip n ∈ S ∧
              FlatCyclic.defect (N n) S = ↑d } := by
  classical
  rw [FlatCyclic.defectCount, Nat.card_congr (equivDefectSplit n d), Nat.card_sum]

theorem card_noTip_eq_A (n d : Nat) :
    Nat.card { S : Set (Edge n) //
        FlatCyclic.IsCyclic (N n) S ∧ tip n ∉ S ∧
          FlatCyclic.defect (N n) S = ↑d } =
      A n d := by
  classical
  rw [Nat.card_congr (equivNoTipCyclic n d), card_allowed_triples_eq,
    A_eq_triple_onePlusF]

theorem card_withTip_eq_B (n d : Nat) (hn : 1 ≤ n) :
    Nat.card { S : Set (Edge n) //
        FlatCyclic.IsCyclic (N n) S ∧ tip n ∈ S ∧
          FlatCyclic.defect (N n) S = ↑d } =
      B n d := by
  classical
  rw [Nat.card_congr (equivWithTipCyclic n d), card_nonempty_triples_eq,
    B_eq_triple_gCoeff n d hn]

/-- Main Stage-8 identification: `defectCount (N n) = hCoeff n`. -/
theorem defectMatchesCoeff_holds (n : Nat) (hn : 1 ≤ n) :
    defectMatchesCoeff n := by
  intro d
  rw [defectCount_eq_noTip_add_withTip, card_noTip_eq_A, card_withTip_eq_B n d hn]
  simp [hCoeff]

end DualModel

end ThetaNNNOne
