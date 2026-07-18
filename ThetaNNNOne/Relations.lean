import ThetaNNNOne.Synchronization

/-!
# Sequence relations used by the synchronized-core proof

All sequences are indexed by natural numbers and are understood to be zero to
the left of zero through `prevCoeff`.  The support lemmas supply the analogous
right-hand zero extension for the concrete coefficient sequences.
-/

namespace ThetaNNNOne

def prevCoeff (x : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => x k

@[simp] theorem prevCoeff_zero (x : Nat -> Nat) : prevCoeff x 0 = 0 := rfl

@[simp] theorem prevCoeff_succ (x : Nat -> Nat) (k : Nat) :
    prevCoeff x (k + 1) = x k := rfl

def LogConcave (x : Nat -> Nat) : Prop :=
  forall k, x k * x k >= prevCoeff x k * x (k + 1)

/-- The shifted binomial kernel `f` is log-concave with the project's zero extension. -/
theorem logConcave_fCoeff (n : Nat) : LogConcave (fCoeff n) := by
  intro k
  cases k with
  | zero => simp [prevCoeff]
  | succ k =>
      cases k with
      | zero => simp [prevCoeff]
      | succ k =>
          simp only [prevCoeff_succ, fCoeff_succ]
          exact Nat.choose_adjacent_minor n (k + 2) (k + 3) (by omega)

def FirstSyncCross (x y : Nat -> Nat) (k : Nat) : Prop :=
  x k * y k >= prevCoeff x k * y (k + 1)

def SecondSyncCross (x y : Nat -> Nat) (k : Nat) : Prop :=
  x k * y k >= x (k + 1) * prevCoeff y k

def Synchronized (x y : Nat -> Nat) : Prop :=
  LogConcave x /\ LogConcave y /\ NoInternalZeros x /\ NoInternalZeros y /\
    (forall k, FirstSyncCross x y k) /\
    (forall k, SecondSyncCross x y k)

def PartiallySynchronized (x y : Nat -> Nat) : Prop :=
  forall m l, l <= m ->
    x m * y l + x l * y m >=
      x (m + 1) * prevCoeff y l + prevCoeff x l * y (m + 1)

theorem firstSyncCross_zero (n : Nat) : FirstSyncCross (U n) (V n) 0 := by
  simp [FirstSyncCross]

theorem firstSyncCross_one (n : Nat) : FirstSyncCross (U n) (V n) 1 := by
  simp [FirstSyncCross]

theorem secondSyncCross_zero (n : Nat) : SecondSyncCross (U n) (V n) 0 := by
  simp [SecondSyncCross]

theorem secondSyncCross_one (n : Nat) : SecondSyncCross (U n) (V n) 1 := by
  simp [SecondSyncCross]

private theorem firstSyncCross_two_algebra (n p q : Nat) :
    (p * p + 3 * q) * (3 * (n + 1) * p) =
      3 * p * (p * p + 3 * (n + 1) * q) + 3 * n * (p * p * p) := by
  simp [Nat.add_mul, Nat.mul_add]
  ac_rfl

theorem firstSyncCross_two (n : Nat) : FirstSyncCross (U (n + 1)) (V (n + 1)) 2 := by
  unfold FirstSyncCross
  change U (n + 1) 2 * V (n + 1) 2 >= U (n + 1) 1 * V (n + 1) 3
  rw [U_two, V_two, U_one, V_three]
  rw [firstSyncCross_two_algebra]
  omega

private theorem core_factor_comparison (cNow cPrev fPrev fNow : Nat)
    (h : cNow * fPrev >= cPrev * fNow) :
    (cNow + 3 * fNow) * fPrev >= (cPrev + 3 * fPrev) * fNow := by
  have hadd := Nat.add_le_add_right h (3 * fNow * fPrev)
  calc
    (cNow + 3 * fNow) * fPrev = cNow * fPrev + 3 * fNow * fPrev := by
      rw [Nat.add_mul]
    _ >= cPrev * fNow + 3 * fNow * fPrev := hadd
    _ = (cPrev + 3 * fPrev) * fNow := by
      rw [Nat.add_mul]
      ac_rfl

theorem firstSyncCross_succ_of_convolution_comparison (n k : Nat)
    (h : c n (k + 1) * fCoeff n k >= c n k * fCoeff n (k + 1)) :
    FirstSyncCross (U n) (V n) (k + 1) := by
  unfold FirstSyncCross
  change U n (k + 1) * V n (k + 1) >= U n k * V n ((k + 1) + 1)
  rw [V_succ_eq_U_add_endpoint, V_succ_eq_U_add_endpoint]
  unfold U
  have hcore := core_factor_comparison
    (c n (k + 1)) (c n k) (fCoeff n k) (fCoeff n (k + 1)) h
  have hscaled := Nat.mul_le_mul_left (3 * (n - 1)) hcore
  have hbase := Nat.add_le_add_left hscaled
    ((c n (k + 1) + 3 * fCoeff n (k + 1)) *
      (c n k + 3 * fCoeff n k))
  calc
    (c n (k + 1) + 3 * fCoeff n (k + 1)) *
        (c n k + 3 * fCoeff n k + 3 * (n - 1) * fCoeff n k) =
      (c n (k + 1) + 3 * fCoeff n (k + 1)) *
          (c n k + 3 * fCoeff n k) +
        3 * (n - 1) *
          ((c n (k + 1) + 3 * fCoeff n (k + 1)) * fCoeff n k) := by
        simp [Nat.add_mul, Nat.mul_add]
        ac_rfl
    _ >=
      (c n (k + 1) + 3 * fCoeff n (k + 1)) *
          (c n k + 3 * fCoeff n k) +
        3 * (n - 1) *
          ((c n k + 3 * fCoeff n k) * fCoeff n (k + 1)) := hbase
    _ =
      (c n k + 3 * fCoeff n k) *
        (c n (k + 1) + 3 * fCoeff n (k + 1) +
          3 * (n - 1) * fCoeff n (k + 1)) := by
        simp [Nat.add_mul, Nat.mul_add]
        ac_rfl

theorem convolution_comparison_zero (n : Nat) :
    c n 1 * fCoeff n 0 >= c n 0 * fCoeff n 1 := by
  simp

theorem convolution_comparison_one (n : Nat) :
    c n 2 * fCoeff n 1 >= c n 1 * fCoeff n 2 := by
  simp

theorem convolution_comparison_tail {n k : Nat} (h : n <= k + 1) :
    c n (k + 1) * fCoeff n k >= c n k * fCoeff n (k + 1) := by
  have hz : fCoeff n (k + 1) = 0 :=
    fCoeff_eq_zero_of_lt (Nat.lt_succ_of_le h)
  rw [hz]
  simp

theorem firstSyncCross_two_all (n : Nat) : FirstSyncCross (U n) (V n) 2 :=
  firstSyncCross_succ_of_convolution_comparison n 1 (convolution_comparison_one n)

theorem firstSyncCross_tail {n k : Nat} (h : n <= k + 1) :
    FirstSyncCross (U n) (V n) (k + 1) :=
  firstSyncCross_succ_of_convolution_comparison n k (convolution_comparison_tail h)

theorem firstSyncCross_two_parameter_two (k : Nat) :
    FirstSyncCross (U 2) (V 2) k := by
  cases k with
  | zero => exact firstSyncCross_zero 2
  | succ k =>
      cases k with
      | zero => exact firstSyncCross_one 2
      | succ k =>
          exact firstSyncCross_tail (n := 2) (k := k + 1) (by omega)

theorem secondSyncCross_two_parameter_two (k : Nat) :
    SecondSyncCross (U 2) (V 2) k := by
  cases k with
  | zero => exact secondSyncCross_zero 2
  | succ k =>
      cases k with
      | zero => exact secondSyncCross_one 2
      | succ k =>
          cases k with
          | zero =>
              change U 2 2 * V 2 2 >= U 2 3 * V 2 1
              native_decide
          | succ k =>
              unfold SecondSyncCross
              have hU : U 2 (k + 3) = 0 :=
                U_eq_zero_of_two_mul_sub_one_le (n := 2) (k := k + 3) (by omega)
              have hUsucc : U 2 (k + 3 + 1) = 0 :=
                U_eq_zero_of_two_mul_sub_one_le (n := 2) (k := k + 3 + 1) (by omega)
              simp [hU, hUsucc]

theorem logConcave_U_two_parameter : LogConcave (U 2) := by
  intro k
  cases k with
  | zero => native_decide
  | succ k =>
      cases k with
      | zero => native_decide
      | succ k =>
          cases k with
          | zero => native_decide
          | succ k =>
              have hU : U 2 (k + 3) = 0 :=
                U_eq_zero_of_two_mul_sub_one_le (n := 2) (k := k + 3) (by omega)
              have hUsucc : U 2 (k + 3 + 1) = 0 :=
                U_eq_zero_of_two_mul_sub_one_le (n := 2) (k := k + 3 + 1) (by omega)
              simp [hU, hUsucc]

theorem logConcave_V_two_parameter : LogConcave (V 2) := by
  intro k
  cases k with
  | zero => native_decide
  | succ k =>
      cases k with
      | zero => native_decide
      | succ k =>
          cases k with
          | zero => native_decide
          | succ k =>
              cases k with
              | zero => native_decide
              | succ k =>
                  have hV : V 2 (k + 4) = 0 :=
                    V_eq_zero_of_two_mul_le (n := 2) (k := k + 4) (by omega)
                  have hVsucc : V 2 (k + 4 + 1) = 0 :=
                    V_eq_zero_of_two_mul_le (n := 2) (k := k + 4 + 1) (by omega)
                  simp [hV, hVsucc]

theorem synchronized_two_parameter : Synchronized (U 2) (V 2) := by
  refine ⟨logConcave_U_two_parameter, logConcave_V_two_parameter,
    U_noInternalZeros (by decide), V_noInternalZeros (by decide), ?_, ?_⟩
  · exact firstSyncCross_two_parameter_two
  · exact secondSyncCross_two_parameter_two

end ThetaNNNOne
