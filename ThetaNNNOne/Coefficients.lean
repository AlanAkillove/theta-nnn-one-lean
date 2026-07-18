import ThetaNNNOne.BinomialLemmas

/-!
# Coefficient model for `Theta(n,n,n,1)`

The definitions mirror the coefficient model in `manuscript/main.tex`, Section
"Positivity of the Cross Term".  The first milestone keeps everything as
explicit coefficient functions `Nat -> Nat`; polynomial identities are recorded
as coefficient identities.
-/

namespace ThetaNNNOne

/-- Coefficient of `y^k` in `f(y)^2`. -/
def c (n k : Nat) : Nat :=
  ((List.range (k + 1)).map fun i => fCoeff n i * fCoeff n (k - i)).sum

/-- Coefficient of `y^k` in `U = f^2 + 3f`. -/
def U (n k : Nat) : Nat :=
  c n k + 3 * fCoeff n k

/-- Coefficient of `y^k` in `V = y(f^2 + 3nf)`. -/
def V (n k : Nat) : Nat :=
  match k with
  | 0 => 0
  | j + 1 => U n j + 3 * (n - 1) * fCoeff n j

/-- Coefficient of `y^k` in `R = U + 3`. -/
def R (n k : Nat) : Nat :=
  if k = 0 then 3 else U n k

/-- Coefficient of `y^k` in `T = V + 3n^2 y`. -/
def T (n k : Nat) : Nat :=
  V n k + if k = 1 then 3 * n ^ 2 else 0

/-- Coefficient of `y^k` in `A = 1 + fR`. -/
def A (n k : Nat) : Nat :=
  (if k = 0 then 1 else 0) +
    ((List.range (k + 1)).map fun i => fCoeff n i * R n (k - i)).sum

/-- Coefficient of `y^k` in `B = n^3 y + fT`. -/
def B (n k : Nat) : Nat :=
  (if k = 1 then n ^ 3 else 0) +
    ((List.range (k + 1)).map fun i => fCoeff n i * T n (k - i)).sum

/-- Coefficient of the defect generating function `h = A + B`. -/
def hCoeff (n k : Nat) : Nat :=
  A n k + B n k

/-- Coefficient-level form of the manuscript generating-function split `h=A+B`. -/
@[simp] theorem hCoeff_eq_A_add_B (n k : Nat) : hCoeff n k = A n k + B n k := rfl

@[simp] theorem c_zero (n : Nat) : c n 0 = 0 := by
  simp [c]

@[simp] theorem c_one (n : Nat) : c n 1 = 0 := by
  unfold c
  simp [List.range, List.range.loop]

@[simp] theorem U_zero (n : Nat) : U n 0 = 0 := by
  simp [U]

@[simp] theorem V_zero (n : Nat) : V n 0 = 0 := rfl

@[simp] theorem R_zero (n : Nat) : R n 0 = 3 := by
  simp [R]

@[simp] theorem T_zero (n : Nat) : T n 0 = 0 := by
  simp [T]

@[simp] theorem A_zero (n : Nat) : A n 0 = 1 := by
  simp [A]

@[simp] theorem B_zero (n : Nat) : B n 0 = 0 := by
  simp [B]

@[simp] theorem hCoeff_zero (n : Nat) : hCoeff n 0 = 1 := by
  simp [hCoeff]

/--
Paper identity:
`V_k = U_{k-1} + 3(n-1)a_{k-1}`.

The statement is indexed as `V n (k+1)` to avoid predecessor notation, and uses
`fCoeff` so it is also valid at the zero coefficient boundary.
-/
theorem V_succ_eq_U_add_endpoint (n k : Nat) :
    V n (k + 1) = U n k + 3 * (n - 1) * fCoeff n k := by
  rfl

/-! ## Small sanity checks against the manuscript formulas. -/

example : fCoeff 3 1 = 3 := by decide

example : c 3 2 = 9 := by decide

example : U 3 1 = 9 := by decide

example : V 3 2 = 27 := by decide

example : A 2 0 = 1 := by decide

example : B 1 1 = 1 := by decide

example : hCoeff 2 1 = 11 := by decide

end ThetaNNNOne
