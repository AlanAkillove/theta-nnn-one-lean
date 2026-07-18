import ThetaNNNOne.LowDegree

/-!
# Zero-extension boundary checks for the synchronized core

The manuscript treats the first two instances of the first synchronized cross
inequality as immediate from the zero-extension convention.  These are stated
explicitly here so later interior arguments can start at the first nontrivial
index.
-/

namespace ThetaNNNOne

theorem first_cross_zero (n : Nat) :
    U n 0 * V n 0 >= U n 0 * V n 1 := by
  simp

theorem first_cross_one (n : Nat) :
    U n 1 * V n 1 >= U n 0 * V n 2 := by
  simp

end ThetaNNNOne
