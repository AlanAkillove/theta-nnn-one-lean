import ThetaNNNOne.Relations

/-!
# Off-diagonal cross propagation for synchronized sequences

The Hu--Wang--Zhao--Zhao implication `Synchronized → PartiallySynchronized` is
obtained by combining these off-diagonal bounds (in the positive-coefficient
range) with support/zero-extension case analysis.  The positive-range lemmas
below are the algebraic core used by the endpoint-atom argument.
-/

namespace ThetaNNNOne

/-- Once a zero appears after a positive term, the whole right tail vanishes. -/
theorem noInternalZeros_tail_zero {x : Nat -> Nat}
    (hx : NoInternalZeros x) {t : Nat} (hxt : x t = 0)
    {i : Nat} (hit : i ≤ t) (hi : 0 < x i) :
    forall k, t ≤ k → x k = 0 := by
  intro k htk
  by_contra hk
  have hkpos : 0 < x k := Nat.pos_of_ne_zero (by intro hz; exact hk hz)
  have : 0 < x t := hx i t k hit htk hi hkpos
  simp [hxt] at this

/--
Off-diagonal second-cross propagation under `0 < x n`:
for every `t >= n >= 1`, `x t * y n >= x (t+1) * y (n-1)`.
-/
theorem sync_offDiagonal_second_of_pos {x y : Nat -> Nat}
    (hx : LogConcave x) (hcross : forall k, SecondSyncCross x y k)
    (hxnoz : NoInternalZeros x)
    {n t : Nat} (hn : 1 <= n) (ht : n <= t) (hxn : 0 < x n) :
    x t * y n >= x (t + 1) * y (n - 1) := by
  have hstart : x n * y n >= x (n + 1) * y (n - 1) := by
    have h := hcross n
    unfold SecondSyncCross at h
    have hprev : prevCoeff y n = y (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      rw [this]; rfl
    simpa [hprev] using h
  refine Nat.le_induction hstart (fun t _ht IH => ?_) t ht
  by_cases hxt : x t = 0
  · have htail := noInternalZeros_tail_zero hxnoz hxt (by omega) hxn
    simp [htail (t + 1) (by omega), htail (t + 2) (by omega)]
  · have hxtpos : 0 < x t := Nat.pos_of_ne_zero hxt
    have hlc : x (t + 1) * x (t + 1) >= x t * x (t + 2) := by
      simpa [LogConcave, prevCoeff] using hx (t + 1)
    have hmul : (x t * y n) * x (t + 1) >= (x (t + 1) * y (n - 1)) * x (t + 1) :=
      Nat.mul_le_mul_right (x (t + 1)) IH
    have hchain : x t * (x (t + 1) * y n) >= x t * (x (t + 2) * y (n - 1)) := by
      calc
        x t * (x (t + 1) * y n) = (x t * y n) * x (t + 1) := by ac_rfl
        _ >= (x (t + 1) * y (n - 1)) * x (t + 1) := hmul
        _ = x (t + 1) * x (t + 1) * y (n - 1) := by ac_rfl
        _ >= x t * x (t + 2) * y (n - 1) := Nat.mul_le_mul_right _ hlc
        _ = x t * (x (t + 2) * y (n - 1)) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hchain hxtpos

/--
Off-diagonal first-cross propagation under `0 < y n`:
for every `t >= n >= 1`, `x n * y t >= x (n-1) * y (t+1)`.
-/
theorem sync_offDiagonal_first_of_pos {x y : Nat -> Nat}
    (hy : LogConcave y) (hcross : forall k, FirstSyncCross x y k)
    (hynoz : NoInternalZeros y)
    {n t : Nat} (hn : 1 <= n) (ht : n <= t) (hyn : 0 < y n) :
    x n * y t >= x (n - 1) * y (t + 1) := by
  have hstart : x n * y n >= x (n - 1) * y (n + 1) := by
    have h := hcross n
    unfold FirstSyncCross at h
    have hprev : prevCoeff x n = x (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      rw [this]; rfl
    simpa [hprev] using h
  refine Nat.le_induction hstart (fun t _ht IH => ?_) t ht
  by_cases hyt : y t = 0
  · have htail := noInternalZeros_tail_zero hynoz hyt (by omega) hyn
    simp [htail (t + 1) (by omega), htail (t + 2) (by omega)]
  · have hytpos : 0 < y t := Nat.pos_of_ne_zero hyt
    have hlc : y (t + 1) * y (t + 1) >= y t * y (t + 2) := by
      simpa [LogConcave, prevCoeff] using hy (t + 1)
    have hmul : (x n * y t) * y (t + 1) >= (x (n - 1) * y (t + 1)) * y (t + 1) :=
      Nat.mul_le_mul_right (y (t + 1)) IH
    have hchain : y t * (x n * y (t + 1)) >= y t * (x (n - 1) * y (t + 2)) := by
      calc
        y t * (x n * y (t + 1)) = (x n * y t) * y (t + 1) := by ac_rfl
        _ >= (x (n - 1) * y (t + 1)) * y (t + 1) := hmul
        _ = y (t + 1) * y (t + 1) * x (n - 1) := by ac_rfl
        _ >= y t * y (t + 2) * x (n - 1) := Nat.mul_le_mul_right _ hlc
        _ = y t * (x (n - 1) * y (t + 2)) := by ac_rfl
    have h := Nat.le_of_mul_le_mul_left hchain hytpos
    -- `h : x n * y (t+1) >= x (n-1) * y (t+2)`
    have h' : x n * y (t + 1) >= x (n - 1) * y (t + 1 + 1) := by
      simpa [Nat.succ_eq_add_one] using h
    exact h'

theorem partiallySynchronized_zero {x y : Nat -> Nat} (m : Nat) :
    x m * y 0 + x 0 * y m >=
      x (m + 1) * prevCoeff y 0 + prevCoeff x 0 * y (m + 1) := by
  simp [prevCoeff]

/--
Partial synchronicity in the strictly positive window: if both sequences are
positive at the layer index `n >= 1`, the two off-diagonal bounds add to the
desired inequality.
-/
theorem partiallySynchronized_of_pos_layer {x y : Nat -> Nat}
    (h : Synchronized x y) {m n : Nat}
    (hn : 1 <= n) (hmn : n <= m) (hxn : 0 < x n) (hyn : 0 < y n) :
    x m * y n + x n * y m >=
      x (m + 1) * prevCoeff y n + prevCoeff x n * y (m + 1) := by
  rcases h with ⟨hx, hy, hxnoz, hynoz, hfirst, hsecond⟩
  have hA := sync_offDiagonal_second_of_pos hx hsecond hxnoz hn hmn hxn
  have hB := sync_offDiagonal_first_of_pos hy hfirst hynoz hn hmn hyn
  have hprevy : prevCoeff y n = y (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    rw [this]; rfl
  have hprevx : prevCoeff x n = x (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    rw [this]; rfl
  simpa [hprevy, hprevx] using Nat.add_le_add hA hB

end ThetaNNNOne
