import ThetaNNNOne.LowDegree
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive polynomial bounds from the synchronized-core proof

The manuscript shifts the low-index cubic factors by `n = t + 3` so that
their nonnegativity is transparent over natural numbers.  This module records
those terminal positivity facts independently of the coefficient expansions.
-/

namespace ThetaNNNOne

/-- Shifted cubic in the direct `k = 3` second-cross calculation. -/
def kThreeCubic (t : Nat) : Nat :=
  10 * t ^ 3 + 137 * t ^ 2 + 438 * t + 360

theorem kThreeCubic_positive (t : Nat) : 0 < kThreeCubic t := by
  unfold kThreeCubic
  omega

/-- The manuscript's `k=3` cubic becomes `kThreeCubic` under `n=t+3`. -/
theorem kThreeCubic_shift_identity (t : Nat) :
    (10 * ((t : Int) + 3) ^ 3 + 47 * ((t : Int) + 3) ^ 2 -
      114 * ((t : Int) + 3) + 9) = (kThreeCubic t : Int) := by
  unfold kThreeCubic
  push_cast
  ring

theorem manuscript_kThreeCubic_positive {n : Nat} (hn : 3 <= n) :
    0 < (10 * (n : Int) ^ 3 + 47 * (n : Int) ^ 2 - 114 * (n : Int) + 9) := by
  have hnshape : (n : Int) = ((n - 3 : Nat) : Int) + 3 := by omega
  rw [hnshape, kThreeCubic_shift_identity]
  exact_mod_cast kThreeCubic_positive (n - 3)

/-- Shifted cubic in the `k = 4` `U`-side reference bound. -/
def kFourUCubic (t : Nat) : Nat :=
  2 * t ^ 3 + 46 * t ^ 2 + 67 * t + 20

theorem kFourUCubic_positive (t : Nat) : 0 < kFourUCubic t := by
  unfold kFourUCubic
  omega

/-- The manuscript's `k=4` `U`-side cubic becomes `kFourUCubic` under `n=t+3`. -/
theorem kFourUCubic_shift_identity (t : Nat) :
    (2 * ((t : Int) + 3) ^ 3 + 28 * ((t : Int) + 3) ^ 2 -
      155 * ((t : Int) + 3) + 179) = (kFourUCubic t : Int) := by
  unfold kFourUCubic
  push_cast
  ring

theorem manuscript_kFourUCubic_positive {n : Nat} (hn : 3 <= n) :
    0 < (2 * (n : Int) ^ 3 + 28 * (n : Int) ^ 2 - 155 * (n : Int) + 179) := by
  have hnshape : (n : Int) = ((n - 3 : Nat) : Int) + 3 := by omega
  rw [hnshape, kFourUCubic_shift_identity]
  exact_mod_cast kFourUCubic_positive (n - 3)

/-! ## Interior-range polynomial witnesses -/

/-- The positive polynomial `P(k,s)` used in the interior `U` reference bound. -/
def interiorUPoly (k s : Nat) : Nat :=
  (2 * k ^ 2 + 2 * k - 6) * s ^ 3 +
    (6 * k ^ 3 + 19 * k ^ 2 + 19 * k - 6) * s ^ 2 +
    (6 * k ^ 4 + 26 * k ^ 3 + 52 * k ^ 2 + 59 * k + 81) * s +
    2 * k ^ 5 + 9 * k ^ 4 + 30 * k ^ 3 + 50 * k ^ 2 + 54 * k + 135

theorem interiorUPoly_positive (k s : Nat) : 0 < interiorUPoly k s := by
  unfold interiorUPoly
  positivity

/-- The positive polynomial `Q(k,s)` used in the interior `V` reference bound. -/
def interiorVPoly (k s : Nat) : Nat :=
  (k ^ 2 + 5 * k + 6) * s ^ 2 +
    (3 * k ^ 3 + 2 * k ^ 2 + 43 * k + 42) * s +
    2 * k ^ 4 + k ^ 3 + 10 * k ^ 2 + 83 * k + 72

theorem interiorVPoly_positive (k s : Nat) : 0 < interiorVPoly k s := by
  unfold interiorVPoly
  positivity

/-! ## Transition-boundary polynomial witnesses -/

/-- First boundary lower-bound quartic after the shift `n = t + 4`. -/
def boundaryVFirstQuartic (t : Nat) : Nat :=
  5 * t ^ 4 + 71 * t ^ 3 + 400 * t ^ 2 + 1111 * t + 1320

theorem boundaryVFirstQuartic_positive (t : Nat) : 0 < boundaryVFirstQuartic t := by
  unfold boundaryVFirstQuartic
  omega

theorem boundaryVFirstQuartic_shift_identity (t : Nat) :
    (5 * ((t : Int) + 4) ^ 4 - 9 * ((t : Int) + 4) ^ 3 +
      28 * ((t : Int) + 4) ^ 2 + 39 * ((t : Int) + 4) + 12) =
      (boundaryVFirstQuartic t : Int) := by
  unfold boundaryVFirstQuartic
  push_cast
  ring

theorem manuscript_boundaryVFirstQuartic_positive {n : Nat} (hn : 4 <= n) :
    0 < (5 * (n : Int) ^ 4 - 9 * (n : Int) ^ 3 +
      28 * (n : Int) ^ 2 + 39 * (n : Int) + 12) := by
  have hnshape : (n : Int) = ((n - 4 : Nat) : Int) + 4 := by omega
  rw [hnshape, boundaryVFirstQuartic_shift_identity]
  exact_mod_cast boundaryVFirstQuartic_positive (n - 4)

/-- Second boundary lower-bound quartic after the shift `n = t + 3`. -/
def boundaryVSecondQuartic (t : Nat) : Nat :=
  5 * t ^ 4 + 55 * t ^ 3 + 241 * t ^ 2 + 509 * t + 432

theorem boundaryVSecondQuartic_positive (t : Nat) : 0 < boundaryVSecondQuartic t := by
  unfold boundaryVSecondQuartic
  omega

theorem boundaryVSecondQuartic_shift_identity (t : Nat) :
    (5 * ((t : Int) + 3) ^ 4 - 5 * ((t : Int) + 3) ^ 3 +
      16 * ((t : Int) + 3) ^ 2 + 8 * ((t : Int) + 3) - 6) =
      (boundaryVSecondQuartic t : Int) := by
  unfold boundaryVSecondQuartic
  push_cast
  ring

theorem manuscript_boundaryVSecondQuartic_positive {n : Nat} (hn : 3 <= n) :
    0 < (5 * (n : Int) ^ 4 - 5 * (n : Int) ^ 3 +
      16 * (n : Int) ^ 2 + 8 * (n : Int) - 6) := by
  have hnshape : (n : Int) = ((n - 3 : Nat) : Int) + 3 := by omega
  rw [hnshape, boundaryVSecondQuartic_shift_identity]
  exact_mod_cast boundaryVSecondQuartic_positive (n - 3)

/-- Third boundary lower-bound cubic after the shift `n = t + 3`. -/
def boundaryVThirdCubic (t : Nat) : Nat :=
  3 * t ^ 3 + 26 * t ^ 2 + 78 * t + 85

theorem boundaryVThirdCubic_positive (t : Nat) : 0 < boundaryVThirdCubic t := by
  unfold boundaryVThirdCubic
  omega

theorem boundaryVThirdCubic_shift_identity (t : Nat) :
    (3 * ((t : Int) + 3) ^ 3 - ((t : Int) + 3) ^ 2 +
      3 * ((t : Int) + 3) + 4) =
      (boundaryVThirdCubic t : Int) := by
  unfold boundaryVThirdCubic
  push_cast
  ring

theorem manuscript_boundaryVThirdCubic_positive {n : Nat} (hn : 3 <= n) :
    0 < (3 * (n : Int) ^ 3 - (n : Int) ^ 2 + 3 * (n : Int) + 4) := by
  have hnshape : (n : Int) = ((n - 3 : Nat) : Int) + 3 := by omega
  rw [hnshape, boundaryVThirdCubic_shift_identity]
  exact_mod_cast boundaryVThirdCubic_positive (n - 3)

end ThetaNNNOne
