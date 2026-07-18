import ThetaNNNOne.LowDegree

/-!
# Support bounds for the coefficient model

The first bounds formalize the right-hand zero extension used repeatedly in
the synchronized-core proof in `main.tex`.
-/

namespace ThetaNNNOne

private theorem nat_list_sum_eq_zero (xs : List Nat)
    (h : forall x, x ∈ xs -> x = 0) : xs.sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.sum_cons, h x (by simp)]
      simpa using ih (fun y hy => h y (by simp [hy]))

private theorem nat_list_sum_pos_of_mem {xs : List Nat} {x : Nat}
    (hx : x ∈ xs) (hpos : 0 < x) : 0 < xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with hxy | hxs
      · subst y
        simp [Nat.add_pos_left hpos]
      · exact Nat.lt_of_lt_of_le (ih hxs) (Nat.le_add_left _ _)

theorem c_eq_zero_of_two_mul_sub_one_le {n k : Nat} (h : 2 * n - 1 <= k) :
    c n k = 0 := by
  unfold c
  apply nat_list_sum_eq_zero
  intro term hterm
  simp only [List.mem_map] at hterm
  rcases hterm with ⟨i, hi, rfl⟩
  have hik : i < k + 1 := List.mem_range.mp hi
  by_cases hni : n <= i
  · have hz : fCoeff n i = 0 :=
      fCoeff_eq_zero_of_lt (Nat.lt_succ_of_le hni)
    simp [hz]
  · have hin : i < n := Nat.lt_of_not_ge hni
    have hsum : n + i <= k := by omega
    have hsub : n <= k - i := Nat.le_sub_of_add_le hsum
    have hz : fCoeff n (k - i) = 0 :=
      fCoeff_eq_zero_of_lt (Nat.lt_succ_of_le hsub)
    simp [hz]

theorem U_eq_zero_of_two_mul_sub_one_le {n k : Nat} (h : 2 * n - 1 <= k) :
    U n k = 0 := by
  unfold U
  have hc : c n k = 0 := c_eq_zero_of_two_mul_sub_one_le h
  have hf : fCoeff n k = 0 := fCoeff_eq_zero_of_lt (by omega)
  simp [hc, hf]

theorem V_eq_zero_of_two_mul_le {n k : Nat} (h : 2 * n <= k) :
    V n k = 0 := by
  cases k with
  | zero => rfl
  | succ j =>
      rw [V_succ_eq_U_add_endpoint]
      have hU : U n j = 0 := U_eq_zero_of_two_mul_sub_one_le (by omega)
      have hf : fCoeff n j = 0 := fCoeff_eq_zero_of_lt (by omega)
      simp [hU, hf]

theorem R_eq_zero_of_two_mul_sub_one_le {n k : Nat}
    (hk : k = 0 -> False) (h : 2 * n - 1 <= k) :
    R n k = 0 := by
  unfold R
  split
  · rename_i heq
    exact False.elim (hk heq)
  · exact U_eq_zero_of_two_mul_sub_one_le h

theorem T_eq_zero_of_two_mul_le {n k : Nat} (h : 2 * n <= k) :
    T n k = 0 := by
  unfold T
  have hV : V n k = 0 := V_eq_zero_of_two_mul_le h
  by_cases hk : k = 1
  · subst k
    have hn : n = 0 := by omega
    subst n
    simp
  · simp [hV, hk]

theorem c_two_positive {n : Nat} (hn : 2 <= n) : 0 < c n 2 := by
  rw [c_two]
  exact Nat.mul_pos
    (fCoeff_positive (by omega) hn)
    (fCoeff_positive (by omega) hn)

theorem c_last_positive {n : Nat} (hn : 2 <= n) : 0 < c n (2 * n - 2) := by
  unfold c
  have hsub : (2 * n - 2) - (n - 1) = n - 1 := by omega
  apply nat_list_sum_pos_of_mem
    (x := fCoeff n (n - 1) * fCoeff n ((2 * n - 2) - (n - 1)))
  · apply List.mem_map.mpr
    refine ⟨n - 1, List.mem_range.mpr ?_, rfl⟩
    omega
  · rw [hsub]
    exact Nat.mul_pos
      (fCoeff_positive (by omega) (by omega))
      (fCoeff_positive (by omega) (by omega))

theorem c_positive_of_two_le_of_le_two_mul_sub_two {n k : Nat}
    (hn : 2 <= n) (hk : 2 <= k) (hupper : k <= 2 * n - 2) : 0 < c n k := by
  unfold c
  by_cases hkn : k <= n
  · apply nat_list_sum_pos_of_mem
      (x := fCoeff n 1 * fCoeff n (k - 1))
    · apply List.mem_map.mpr
      refine ⟨1, List.mem_range.mpr ?_, rfl⟩
      omega
    · exact Nat.mul_pos
        (fCoeff_positive (by omega) (by omega))
        (fCoeff_positive (by omega) (by omega))
  · have hnk : n < k := Nat.lt_of_not_ge hkn
    let i := k - (n - 1)
    have hisub : k - i = n - 1 := by
      dsimp [i]
      omega
    apply nat_list_sum_pos_of_mem
      (x := fCoeff n i * fCoeff n (k - i))
    · apply List.mem_map.mpr
      refine ⟨i, List.mem_range.mpr ?_, rfl⟩
      dsimp [i]
      omega
    · rw [hisub]
      exact Nat.mul_pos
        (fCoeff_positive (by
          dsimp [i]
          omega) (by
          dsimp [i]
          omega))
        (fCoeff_positive (by omega) (by omega))

theorem U_one_positive {n : Nat} (hn : 2 <= n) : 0 < U n 1 := by
  rw [U_one]
  exact Nat.mul_pos (by omega) (fCoeff_positive (by omega) hn)

theorem U_last_positive {n : Nat} (hn : 2 <= n) : 0 < U n (2 * n - 2) := by
  unfold U
  have hf : fCoeff n (2 * n - 2) = 0 := fCoeff_eq_zero_of_lt (by omega)
  simp [hf, c_last_positive hn]

theorem U_positive_of_one_le_of_le_two_mul_sub_two {n k : Nat}
    (hn : 2 <= n) (hk : 1 <= k) (hupper : k <= 2 * n - 2) : 0 < U n k := by
  by_cases hkone : k = 1
  · subst k
    exact U_one_positive hn
  · have hktwo : 2 <= k := by omega
    have hc : 0 < c n k := c_positive_of_two_le_of_le_two_mul_sub_two hn hktwo hupper
    unfold U
    omega

theorem V_two_positive {n : Nat} (hn : 2 <= n) : 0 < V n 2 := by
  rw [V_two]
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
    (fCoeff_positive (by omega) hn)

theorem V_last_positive {n : Nat} (hn : 2 <= n) : 0 < V n (2 * n - 1) := by
  rw [show 2 * n - 1 = (2 * n - 2) + 1 by omega,
    V_succ_eq_U_add_endpoint]
  have hf : fCoeff n (2 * n - 2) = 0 := fCoeff_eq_zero_of_lt (by omega)
  simp [hf, U_last_positive hn]

theorem V_positive_of_two_le_of_le_two_mul_sub_one {n k : Nat}
    (hn : 2 <= n) (hk : 2 <= k) (hupper : k <= 2 * n - 1) : 0 < V n k := by
  rw [show k = (k - 1) + 1 by omega, V_succ_eq_U_add_endpoint]
  have hU : 0 < U n (k - 1) :=
    U_positive_of_one_le_of_le_two_mul_sub_two hn (by omega) (by omega)
  omega

theorem R_positive_of_le_two_mul_sub_two {n k : Nat}
    (hn : 2 <= n) (hupper : k <= 2 * n - 2) : 0 < R n k := by
  by_cases hkzero : k = 0
  · subst k
    simp
  · unfold R
    split
    · rename_i heq
      exact False.elim (hkzero heq)
    · exact U_positive_of_one_le_of_le_two_mul_sub_two hn (by omega) hupper

theorem T_positive_of_one_le_of_le_two_mul_sub_one {n k : Nat}
    (hn : 2 <= n) (hk : 1 <= k) (hupper : k <= 2 * n - 1) : 0 < T n k := by
  by_cases hkone : k = 1
  · subst k
    rw [T_one]
    exact Nat.mul_pos (by omega) (Nat.pow_pos_iff.mpr (Or.inl (by omega)))
  · unfold T
    have hlt : 1 < k :=
      Nat.lt_of_le_of_ne hk (fun heq => hkone heq.symm)
    have hV : 0 < V n k :=
      V_positive_of_two_le_of_le_two_mul_sub_one hn (Nat.succ_le_iff.mpr hlt) hupper
    simp only [if_neg hkone, Nat.add_zero]
    exact hV

end ThetaNNNOne
