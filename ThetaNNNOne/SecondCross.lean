import ThetaNNNOne.FirstCross

/-!
# The ratio-sandwich reduction for the second synchronized cross inequality

The paper uses a positive reference ratio `p / q`.  This file records the
division-free form of that argument: two cross-multiplied ratio bounds imply
the second synchronization cross inequality.
-/

namespace ThetaNNNOne

/--
Division-free ratio sandwich.  The hypotheses express
`x (k+1) / x k <= p / q <= y k / prevCoeff y k`, after cross multiplication.
-/
theorem secondSyncCross_of_reference_bounds
    {x y : Nat -> Nat} {k p q : Nat}
    (hp : 0 < p) (hq : 0 < q)
    (hx : q * x (k + 1) <= p * x k)
    (hy : p * prevCoeff y k <= q * y k) :
    SecondSyncCross x y k := by
  unfold SecondSyncCross
  have hmul := Nat.mul_le_mul hx hy
  have hpq : 0 < p * q := Nat.mul_pos hp hq
  show x (k + 1) * prevCoeff y k <= x k * y k
  exact Nat.le_of_mul_le_mul_left (by
    calc
      (p * q) * (x (k + 1) * prevCoeff y k) =
          (q * x (k + 1)) * (p * prevCoeff y k) := by
            ac_rfl
      _ <= (p * x k) * (q * y k) := hmul
      _ = (p * q) * (x k * y k) := by
            ac_rfl) hpq

/--
The concrete reference ratio from the manuscript, written without division.
At indices below the right support boundary, its numerator is positive.
-/
def referenceNumerator (n k : Nat) : Nat := 2 * n - k - 1

def referenceDenominator (k : Nat) : Nat := k + 2

private theorem sub_sub_positive_of_le {m k : Nat} (hm : 2 <= m) (h : k <= m - 2) :
    0 < m - k - 1 := by
  have hsum : k + 2 <= m := (Nat.le_sub_iff_add_le hm).mp h
  have hlt : k + 1 < m := Nat.lt_of_lt_of_le (by omega) hsum
  simpa [Nat.sub_sub, Nat.add_comm] using Nat.sub_pos_of_lt hlt

theorem referenceDenominator_positive (k : Nat) : 0 < referenceDenominator k := by
  unfold referenceDenominator
  omega

theorem referenceNumerator_positive_of_le {n k : Nat}
    (hn : 1 <= n) (h : k <= 2 * n - 2) : 0 < referenceNumerator n k := by
  unfold referenceNumerator
  have htwo : 2 <= 2 * n := by
    simpa using Nat.mul_le_mul_left 2 hn
  exact sub_sub_positive_of_le htwo h

theorem secondSyncCross_of_binomial_reference_bounds
    {n k : Nat}
    (hnum : 0 < referenceNumerator n k)
    (hU : referenceDenominator k * U n (k + 1) <=
      referenceNumerator n k * U n k)
    (hV : referenceNumerator n k * prevCoeff (V n) k <=
      referenceDenominator k * V n k) :
    SecondSyncCross (U n) (V n) k := by
  exact secondSyncCross_of_reference_bounds hnum (referenceDenominator_positive k) hU hV


/-! ## Zero-extension boundary cases -/

theorem secondSyncCross_two (n : Nat) : SecondSyncCross (U n) (V n) 2 := by
  unfold SecondSyncCross
  change U n 2 * V n 2 >= U n 3 * V n 1
  simp

theorem secondSyncCross_tail {n k : Nat} (h : 2 * n - 1 <= k) :
    SecondSyncCross (U n) (V n) k := by
  unfold SecondSyncCross
  have hU : U n k = 0 := U_eq_zero_of_two_mul_sub_one_le h
  have hUsucc : U n (k + 1) = 0 :=
    U_eq_zero_of_two_mul_sub_one_le (by omega)
  simp [hU, hUsucc]

/-! ## Degenerate parameters -/

private theorem synchronized_of_everywhere_zero {x y : Nat -> Nat}
    (hx : forall k, x k = 0) (hy : forall k, y k = 0) : Synchronized x y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    simp [hx]
  · intro k
    simp [hy]
  · intro i j k hij hjk hxi hxk
    rw [hx i] at hxi
    omega
  · intro i j k hij hjk hyi hyk
    rw [hy i] at hyi
    omega
  · intro k
    simp [FirstSyncCross, hx, hy]
  · intro k
    simp [SecondSyncCross, hx, hy]

theorem U_zero_parameter (k : Nat) : U 0 k = 0 :=
  U_eq_zero_of_two_mul_sub_one_le (by omega)

theorem V_zero_parameter (k : Nat) : V 0 k = 0 :=
  V_eq_zero_of_two_mul_le (by omega)

theorem U_one_parameter (k : Nat) : U 1 k = 0 := by
  cases k with
  | zero => simp
  | succ k => exact U_eq_zero_of_two_mul_sub_one_le (by omega)

theorem V_one_parameter (k : Nat) : V 1 k = 0 := by
  cases k with
  | zero => simp
  | succ k =>
      cases k with
      | zero => simp
      | succ k => exact V_eq_zero_of_two_mul_le (by omega)

theorem synchronized_zero_parameter : Synchronized (U 0) (V 0) :=
  synchronized_of_everywhere_zero U_zero_parameter V_zero_parameter

theorem synchronized_one_parameter : Synchronized (U 1) (V 1) :=
  synchronized_of_everywhere_zero U_one_parameter V_one_parameter

/-! ## The first general-branch parameter -/

theorem secondSyncCross_three_parameter (k : Nat) :
    SecondSyncCross (U 3) (V 3) k := by
  cases k with
  | zero => exact secondSyncCross_zero 3
  | succ k =>
      cases k with
      | zero => exact secondSyncCross_one 3
      | succ k =>
          cases k with
          | zero => exact secondSyncCross_two 3
          | succ k =>
              cases k with
              | zero =>
                  change U 3 3 * V 3 3 >= U 3 4 * V 3 2
                  native_decide
              | succ k =>
                  cases k with
                  | zero =>
                      change U 3 4 * V 3 4 >= U 3 5 * V 3 3
                      native_decide
                  | succ k =>
                      exact secondSyncCross_tail (n := 3) (k := k + 5) (by omega)

theorem logConcave_U_three_parameter : LogConcave (U 3) := by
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
                  cases k with
                  | zero => native_decide
                  | succ k =>
                      have hU : U 3 (k + 5) = 0 :=
                        U_eq_zero_of_two_mul_sub_one_le (by omega)
                      have hUsucc : U 3 (k + 5 + 1) = 0 :=
                        U_eq_zero_of_two_mul_sub_one_le (by omega)
                      simp [hU, hUsucc]

theorem logConcave_V_three_parameter : LogConcave (V 3) := by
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
                  cases k with
                  | zero => native_decide
                  | succ k =>
                      cases k with
                      | zero => native_decide
                      | succ k =>
                          have hV : V 3 (k + 6) = 0 :=
                            V_eq_zero_of_two_mul_le (by omega)
                          have hVsucc : V 3 (k + 6 + 1) = 0 :=
                            V_eq_zero_of_two_mul_le (by omega)
                          simp [hV, hVsucc]

theorem synchronized_three_parameter : Synchronized (U 3) (V 3) := by
  exact And.intro logConcave_U_three_parameter
    (And.intro logConcave_V_three_parameter
          (And.intro (U_noInternalZeros (by omega))
        (And.intro (V_noInternalZeros (by omega))
          (And.intro (firstSyncCross_all 3) secondSyncCross_three_parameter))))

/-! ## The second general-branch parameter -/

theorem secondSyncCross_four_parameter (k : Nat) :
    SecondSyncCross (U 4) (V 4) k := by
  cases k with
  | zero => exact secondSyncCross_zero 4
  | succ k =>
      cases k with
      | zero => exact secondSyncCross_one 4
      | succ k =>
          cases k with
          | zero => exact secondSyncCross_two 4
          | succ k =>
              cases k with
              | zero =>
                  change U 4 3 * V 4 3 >= U 4 4 * V 4 2
                  native_decide
              | succ k =>
                  cases k with
                  | zero =>
                      change U 4 4 * V 4 4 >= U 4 5 * V 4 3
                      native_decide
                  | succ k =>
                      cases k with
                      | zero =>
                          change U 4 5 * V 4 5 >= U 4 6 * V 4 4
                          native_decide
                      | succ k =>
                          cases k with
                          | zero =>
                              change U 4 6 * V 4 6 >= U 4 7 * V 4 5
                              native_decide
                          | succ k =>
                              exact secondSyncCross_tail (n := 4) (k := k + 7) (by omega)

theorem logConcave_U_four_parameter : LogConcave (U 4) := by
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
                  cases k with
                  | zero => native_decide
                  | succ k =>
                      cases k with
                      | zero => native_decide
                      | succ k =>
                          have hU : U 4 (k + 7) = 0 :=
                            U_eq_zero_of_two_mul_sub_one_le (by omega)
                          simp [hU]

theorem logConcave_V_four_parameter : LogConcave (V 4) := by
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
                  cases k with
                  | zero => native_decide
                  | succ k =>
                      cases k with
                      | zero => native_decide
                      | succ k =>
                          cases k with
                          | zero => native_decide
                          | succ k =>
                              have hV : V 4 (k + 8) = 0 :=
                                V_eq_zero_of_two_mul_le (by omega)
                              simp [hV]

theorem synchronized_four_parameter : Synchronized (U 4) (V 4) := by
  exact And.intro logConcave_U_four_parameter
    (And.intro logConcave_V_four_parameter
      (And.intro (U_noInternalZeros (by omega))
        (And.intro (V_noInternalZeros (by omega))
          (And.intro (firstSyncCross_all 4) secondSyncCross_four_parameter))))

/-! ## The third general-branch parameter -/

/-- The second cross family at `n = 5`; the finite support is computed exactly. -/
theorem secondSyncCross_five_parameter (k : Nat) :
    SecondSyncCross (U 5) (V 5) k := by
  cases k with
  | zero => exact secondSyncCross_zero 5
  | succ k =>
      cases k with
      | zero => exact secondSyncCross_one 5
      | succ k =>
          cases k with
          | zero => exact secondSyncCross_two 5
          | succ k =>
              cases k with
              | zero => unfold SecondSyncCross; native_decide
              | succ k =>
                  cases k with
                  | zero => unfold SecondSyncCross; native_decide
                  | succ k =>
                      cases k with
                      | zero => unfold SecondSyncCross; native_decide
                      | succ k =>
                          cases k with
                          | zero => unfold SecondSyncCross; native_decide
                          | succ k =>
                              cases k with
                              | zero => unfold SecondSyncCross; native_decide
                              | succ k =>
                                  cases k with
                                  | zero => unfold SecondSyncCross; native_decide
                                  | succ k =>
                                      exact secondSyncCross_tail (n := 5) (k := k + 9) (by omega)

theorem logConcave_U_five_parameter : LogConcave (U 5) := by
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
                                  cases k with
                                  | zero => native_decide
                                  | succ k =>
                                      have hU : U 5 (k + 9) = 0 :=
                                        U_eq_zero_of_two_mul_sub_one_le (by omega)
                                      have hUsucc : U 5 (k + 9 + 1) = 0 :=
                                        U_eq_zero_of_two_mul_sub_one_le (by omega)
                                      simp [hU, hUsucc]

theorem logConcave_V_five_parameter : LogConcave (V 5) := by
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
                                  cases k with
                                  | zero => native_decide
                                  | succ k =>
                                      cases k with
                                      | zero => native_decide
                                      | succ k =>
                                          have hV : V 5 (k + 10) = 0 :=
                                            V_eq_zero_of_two_mul_le (by omega)
                                          have hVsucc : V 5 (k + 10 + 1) = 0 :=
                                            V_eq_zero_of_two_mul_le (by omega)
                                          simp [hV, hVsucc]

theorem synchronized_five_parameter : Synchronized (U 5) (V 5) := by
  exact And.intro logConcave_U_five_parameter
    (And.intro logConcave_V_five_parameter
      (And.intro (U_noInternalZeros (by omega))
        (And.intro (V_noInternalZeros (by omega))
          (And.intro (firstSyncCross_all 5) secondSyncCross_five_parameter))))

end ThetaNNNOne
