import ThetaNNNOne.Support

/-!
# Supports and synchronization predicates

This file packages the coefficient support facts in the form used by the
synchronized-core argument in `main.tex`.
-/

namespace ThetaNNNOne

def HasPositiveSupport (x : Nat -> Nat) (lo hi : Nat) : Prop :=
  forall k, 0 < x k <-> lo <= k /\ k <= hi

def NoInternalZeros (x : Nat -> Nat) : Prop :=
  forall i j k, i <= j -> j <= k -> 0 < x i -> 0 < x k -> 0 < x j

theorem hasPositiveSupport_noInternalZeros {x : Nat -> Nat} {lo hi : Nat}
    (h : HasPositiveSupport x lo hi) : NoInternalZeros x := by
  intro i j k hij hjk hi hk
  have his := (h i).mp hi
  have hks := (h k).mp hk
  exact (h j).mpr ⟨Nat.le_trans his.1 hij, Nat.le_trans hjk hks.2⟩

theorem c_positive_iff {n k : Nat} (hn : 2 <= n) :
    0 < c n k <-> 2 <= k /\ k <= 2 * n - 2 := by
  constructor
  · intro hp
    constructor
    · by_cases hlower : 2 <= k
      · exact hlower
      · have hle : k <= 1 := by omega
        cases k with
        | zero => simp at hp
        | succ k =>
            cases k with
            | zero => simp at hp
            | succ k => omega
    · by_cases hupper : k <= 2 * n - 2
      · exact hupper
      · have htail : 2 * n - 1 <= k := by omega
        have hz : c n k = 0 := c_eq_zero_of_two_mul_sub_one_le htail
        rw [hz] at hp
        omega
  · intro h
    exact c_positive_of_two_le_of_le_two_mul_sub_two hn h.1 h.2

theorem fCoeff_positive_iff {n k : Nat} (hn : 2 <= n) :
    0 < fCoeff n k <-> 1 <= k /\ k <= n - 1 := by
  constructor
  · intro hp
    constructor
    · by_contra hk
      have hkzero : k = 0 := by omega
      subst k
      simp at hp
    · by_contra hk
      have hnk : n <= k := by omega
      have hz : fCoeff n k = 0 := fCoeff_eq_zero_of_lt (by omega)
      rw [hz] at hp
      omega
  · intro h
    exact fCoeff_positive (by omega) (by omega)

theorem U_positive_iff {n k : Nat} (hn : 2 <= n) :
    0 < U n k <-> 1 <= k /\ k <= 2 * n - 2 := by
  constructor
  · intro hp
    constructor
    · by_cases hlower : 1 <= k
      · exact hlower
      · have hkzero : k = 0 := by omega
        subst k
        simp at hp
    · by_cases hupper : k <= 2 * n - 2
      · exact hupper
      · have htail : 2 * n - 1 <= k := by omega
        have hz : U n k = 0 := U_eq_zero_of_two_mul_sub_one_le htail
        rw [hz] at hp
        omega
  · intro h
    exact U_positive_of_one_le_of_le_two_mul_sub_two hn h.1 h.2

theorem V_positive_iff {n k : Nat} (hn : 2 <= n) :
    0 < V n k <-> 2 <= k /\ k <= 2 * n - 1 := by
  constructor
  · intro hp
    constructor
    · by_cases hlower : 2 <= k
      · exact hlower
      · have hle : k <= 1 := by omega
        cases k with
        | zero => simp at hp
        | succ k =>
            cases k with
            | zero => simp at hp
            | succ k => omega
    · by_cases hupper : k <= 2 * n - 1
      · exact hupper
      · have htail : 2 * n <= k := by omega
        have hz : V n k = 0 := V_eq_zero_of_two_mul_le htail
        rw [hz] at hp
        omega
  · intro h
    exact V_positive_of_two_le_of_le_two_mul_sub_one hn h.1 h.2

theorem R_positive_iff {n k : Nat} (hn : 2 <= n) :
    0 < R n k <-> k <= 2 * n - 2 := by
  constructor
  · intro hp
    by_cases hupper : k <= 2 * n - 2
    · exact hupper
    · have htail : 2 * n - 1 <= k := by omega
      have hkzero : k = 0 -> False := by omega
      have hz : R n k = 0 := R_eq_zero_of_two_mul_sub_one_le hkzero htail
      rw [hz] at hp
      omega
  · intro hupper
    exact R_positive_of_le_two_mul_sub_two hn hupper

theorem T_positive_iff {n k : Nat} (hn : 2 <= n) :
    0 < T n k <-> 1 <= k /\ k <= 2 * n - 1 := by
  constructor
  · intro hp
    constructor
    · by_cases hlower : 1 <= k
      · exact hlower
      · have hkzero : k = 0 := by omega
        subst k
        simp at hp
    · by_cases hupper : k <= 2 * n - 1
      · exact hupper
      · have htail : 2 * n <= k := by omega
        have hz : T n k = 0 := T_eq_zero_of_two_mul_le htail
        rw [hz] at hp
        omega
  · intro h
    exact T_positive_of_one_le_of_le_two_mul_sub_one hn h.1 h.2

theorem c_hasPositiveSupport {n : Nat} (hn : 2 <= n) :
    HasPositiveSupport (c n) 2 (2 * n - 2) := by
  intro k
  exact c_positive_iff hn

theorem fCoeff_hasPositiveSupport {n : Nat} (hn : 2 <= n) :
    HasPositiveSupport (fCoeff n) 1 (n - 1) := by
  intro k
  exact fCoeff_positive_iff hn

theorem fCoeff_noInternalZeros {n : Nat} (hn : 2 <= n) :
    NoInternalZeros (fCoeff n) :=
  hasPositiveSupport_noInternalZeros (fCoeff_hasPositiveSupport hn)

theorem U_hasPositiveSupport {n : Nat} (hn : 2 <= n) :
    HasPositiveSupport (U n) 1 (2 * n - 2) := by
  intro k
  exact U_positive_iff hn

theorem V_hasPositiveSupport {n : Nat} (hn : 2 <= n) :
    HasPositiveSupport (V n) 2 (2 * n - 1) := by
  intro k
  exact V_positive_iff hn

theorem R_hasPositiveSupport {n : Nat} (hn : 2 <= n) :
    HasPositiveSupport (R n) 0 (2 * n - 2) := by
  intro k
  constructor
  · intro hp
    exact ⟨Nat.zero_le _, (R_positive_iff hn).mp hp⟩
  · intro h
    exact (R_positive_iff hn).mpr h.2

theorem T_hasPositiveSupport {n : Nat} (hn : 2 <= n) :
    HasPositiveSupport (T n) 1 (2 * n - 1) := by
  intro k
  exact T_positive_iff hn

theorem U_noInternalZeros {n : Nat} (hn : 2 <= n) : NoInternalZeros (U n) :=
  hasPositiveSupport_noInternalZeros (U_hasPositiveSupport hn)

theorem V_noInternalZeros {n : Nat} (hn : 2 <= n) : NoInternalZeros (V n) :=
  hasPositiveSupport_noInternalZeros (V_hasPositiveSupport hn)

theorem R_noInternalZeros {n : Nat} (hn : 2 <= n) : NoInternalZeros (R n) :=
  hasPositiveSupport_noInternalZeros (R_hasPositiveSupport hn)

theorem T_noInternalZeros {n : Nat} (hn : 2 <= n) : NoInternalZeros (T n) :=
  hasPositiveSupport_noInternalZeros (T_hasPositiveSupport hn)

end ThetaNNNOne
