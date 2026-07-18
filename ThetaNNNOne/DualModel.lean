import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Combinatorics.Matroid.Basic
import ThetaNNNOne.Coefficients
import ThetaNNNOne.FlatCyclic

/-!
# Dual combinatorial model for `N_n = M(Θ(n,n,n,1))*`

The manuscript realises `N_n` as a parallel extension of `U_{3,4}` with four
parallel classes of sizes `n, n, n, 1`.  This file records that ground set.

The Mathlib `Matroid` structure on this ground set, and the identification of
its defect counts with `hCoeff`, are left for subsequent Stage-8 work.  The
abstract flat–cyclic duality already lives in `FlatCyclic.lean`.
-/

namespace ThetaNNNOne

namespace DualModel

/-- Ground set of the dual parallel extension: three classes of size `n` and a
singleton tip. -/
abbrev Edge (n : Nat) : Type :=
  Fin 3 × Fin n ⊕ PUnit

/-- Cardinality of the dual ground set: `3n + 1`. -/
theorem card_edge (n : Nat) : Fintype.card (Edge n) = 3 * n + 1 := by
  simp [Edge, Fintype.card_sum, Fintype.card_prod]

/-- The tip element (the size-1 parallel class). -/
def tip (n : Nat) : Edge n :=
  Sum.inr PUnit.unit

/-- Elements of parallel class `i ∈ Fin 3`. -/
def classMembers (n : Nat) (i : Fin 3) : Finset (Edge n) :=
  Finset.univ.image fun j : Fin n => Sum.inl (i, j)

theorem classMembers_card (n : Nat) (i : Fin 3) :
    (classMembers n i).card = n := by
  rw [classMembers, Finset.card_image_of_injective]
  · simp
  · intro a b h
    simpa using Sum.inl.inj h

/-- Target statement: once `N_n` is constructed as a matroid on `Edge n`, its
defect counts recover `hCoeff`. -/
def DefectMatchesCoeff (n : Nat) (M : Matroid (Edge n)) : Prop :=
  ∀ d : Nat, FlatCyclic.defectCount M ↑d = hCoeff n d

end DualModel

end ThetaNNNOne
