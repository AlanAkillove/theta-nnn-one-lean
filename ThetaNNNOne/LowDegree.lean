import ThetaNNNOne.Coefficients

/-!
# Low-degree coefficient formulas

These formulas are the coefficient-level input for the `d = 1, 2` parts of
the manuscript.  They keep binomial coefficients abstract for now; the next
layer will rewrite `a n 1`, `a n 2`, and `a n 3` into closed expressions.
-/

namespace ThetaNNNOne

@[simp] theorem c_two (n : Nat) :
    c n 2 = fCoeff n 1 * fCoeff n 1 := by
  simp [c, List.range, List.range.loop]

@[simp] theorem c_three (n : Nat) :
    c n 3 = fCoeff n 1 * fCoeff n 2 + fCoeff n 2 * fCoeff n 1 := by
  simp [c, List.range, List.range.loop]

@[simp] theorem c_four (n : Nat) :
    c n 4 = fCoeff n 1 * fCoeff n 3 + fCoeff n 2 * fCoeff n 2 +
      fCoeff n 3 * fCoeff n 1 := by
  simp [c, List.range, List.range.loop]
  ac_rfl

@[simp] theorem c_five (n : Nat) :
    c n 5 = fCoeff n 1 * fCoeff n 4 + fCoeff n 2 * fCoeff n 3 +
      fCoeff n 3 * fCoeff n 2 + fCoeff n 4 * fCoeff n 1 := by
  simp [c, List.range, List.range.loop]
  ac_rfl

@[simp] theorem U_one (n : Nat) : U n 1 = 3 * fCoeff n 1 := by
  simp [U]

@[simp] theorem U_two (n : Nat) :
    U n 2 = fCoeff n 1 * fCoeff n 1 + 3 * fCoeff n 2 := by
  simp [U]

@[simp] theorem U_three (n : Nat) :
    U n 3 = fCoeff n 1 * fCoeff n 2 + fCoeff n 2 * fCoeff n 1 +
      3 * fCoeff n 3 := by
  simp [U]

@[simp] theorem U_four (n : Nat) :
    U n 4 = fCoeff n 1 * fCoeff n 3 + fCoeff n 2 * fCoeff n 2 +
      fCoeff n 3 * fCoeff n 1 + 3 * fCoeff n 4 := by
  simp [U]

@[simp] theorem U_five (n : Nat) :
    U n 5 = fCoeff n 1 * fCoeff n 4 + fCoeff n 2 * fCoeff n 3 +
      fCoeff n 3 * fCoeff n 2 + fCoeff n 4 * fCoeff n 1 + 3 * fCoeff n 5 := by
  simp [U]

@[simp] theorem V_one (n : Nat) : V n 1 = 0 := by
  simp [V, U]

@[simp] theorem V_two (n : Nat) :
    V n 2 = 3 * n * fCoeff n 1 := by
  cases n with
  | zero => simp [V, U, Nat.choose]
  | succ n =>
      simp [V, U, Nat.add_mul, Nat.mul_add]
      ac_rfl

@[simp] theorem V_three (n : Nat) :
    V n 3 = fCoeff n 1 * fCoeff n 1 + 3 * n * fCoeff n 2 := by
  cases n with
  | zero => simp [V, U, c, List.range, List.range.loop, Nat.choose]
  | succ n =>
      simp [V, U, c, List.range, List.range.loop, Nat.add_mul, Nat.mul_add]
      ac_rfl

@[simp] theorem V_four (n : Nat) :
    V n 4 = fCoeff n 1 * fCoeff n 2 + fCoeff n 2 * fCoeff n 1 +
      3 * n * fCoeff n 3 := by
  cases n with
  | zero => simp [V, U, c, List.range, List.range.loop, Nat.choose]
  | succ n =>
      simp [V, U, c, List.range, List.range.loop, Nat.add_mul, Nat.mul_add]
      ac_rfl

@[simp] theorem V_five (n : Nat) :
    V n 5 = fCoeff n 1 * fCoeff n 3 + fCoeff n 2 * fCoeff n 2 +
      fCoeff n 3 * fCoeff n 1 + 3 * n * fCoeff n 4 := by
  cases n with
  | zero => simp [V, U, c, List.range, List.range.loop, Nat.choose]
  | succ n =>
      simp [V, U, c, List.range, List.range.loop, Nat.add_mul, Nat.mul_add]
      ac_rfl

@[simp] theorem R_one (n : Nat) : R n 1 = 3 * fCoeff n 1 := by
  simp [R]

@[simp] theorem R_two (n : Nat) :
    R n 2 = fCoeff n 1 * fCoeff n 1 + 3 * fCoeff n 2 := by
  simp [R]

@[simp] theorem T_one (n : Nat) : T n 1 = 3 * n ^ 2 := by
  simp [T]

@[simp] theorem T_two (n : Nat) : T n 2 = 3 * n * fCoeff n 1 := by
  simp [T]

@[simp] theorem A_one (n : Nat) : A n 1 = 3 * fCoeff n 1 := by
  simp [A, List.range, List.range.loop]
  ac_rfl

@[simp] theorem A_two (n : Nat) :
    A n 2 = 3 * fCoeff n 1 * fCoeff n 1 + 3 * fCoeff n 2 := by
  simp [A, List.range, List.range.loop, Nat.mul_add]
  ac_rfl

@[simp] theorem B_one (n : Nat) : B n 1 = n ^ 3 := by
  simp [B, List.range, List.range.loop]

@[simp] theorem B_two (n : Nat) : B n 2 = 3 * n ^ 2 * fCoeff n 1 := by
  simp [B, List.range, List.range.loop]
  ac_rfl

theorem A_three (n : Nat) :
    A n 3 =
      fCoeff n 1 * (fCoeff n 1 * fCoeff n 1 + 3 * fCoeff n 2) +
        fCoeff n 2 * (3 * fCoeff n 1) + fCoeff n 3 * 3 := by
  simp [A, R, U, c, List.range, List.range.loop]
  ac_rfl

theorem B_three (n : Nat) :
    B n 3 =
      fCoeff n 1 * (3 * n * fCoeff n 1) +
        fCoeff n 2 * (3 * n ^ 2) := by
  simp [B, List.range, List.range.loop]

theorem hCoeff_one (n : Nat) :
    hCoeff n 1 = 3 * fCoeff n 1 + n ^ 3 := by
  simp [hCoeff]

theorem hCoeff_two (n : Nat) :
    hCoeff n 2 =
      3 * fCoeff n 1 * fCoeff n 1 + 3 * fCoeff n 2 +
        3 * n ^ 2 * fCoeff n 1 := by
  simp [hCoeff]

theorem hCoeff_three (n : Nat) :
    hCoeff n 3 =
      fCoeff n 1 * (fCoeff n 1 * fCoeff n 1 + 3 * fCoeff n 2) +
        fCoeff n 2 * (3 * fCoeff n 1) + fCoeff n 3 * 3 +
        fCoeff n 1 * (3 * n * fCoeff n 1) +
        fCoeff n 2 * (3 * n ^ 2) := by
  simp [hCoeff, A_three, B_three]
  ac_rfl

end ThetaNNNOne
