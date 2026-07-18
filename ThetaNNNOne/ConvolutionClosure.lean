import ThetaNNNOne.EndpointAtoms
import ThetaNNNOne.TailConvolution
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Convolution closure for partial synchronicity (Hu-Wang-Zhao-Zhao Theorem 3.7)

If `x ~_p y` (`PartiallySynchronized x y`) and `z` is log-concave, then the
convolutions `z * x` and `z * y` are again partially synchronized.  This file
proves the diagonal instance of that theorem, which is exactly what is needed
for the mixed-term cross inequality `cross_d >= 0`.

The proof follows the manuscript route:
1.  Extend `PartiallySynchronized` to an integer-indexed bilinear form
    `syncForm` via the zero extension `seqAt`.
2.  A single step of that extended relation.
3.  An antisymmetry identity for the "defect" bilinear form `g`.
4.  A general combinatorial lemma bounding a signed double sum below by zero,
    using `g`'s antisymmetry, its sign on the diagonal `k >= l`, and the extra
    balance monotonicity available for a log-concave, no-internal-zero kernel
    `z`.
5.  Assembling the diagonal case of the closure theorem for
    `coefficientConvolution`.
-/

namespace ThetaNNNOne

open Finset

/-! ## Integer zero-extension -/

/-- Zero-extend a `Nat`-indexed sequence to `Int`, with value `0` on negatives. -/
def seqAt (x : Nat -> Nat) : Int -> Nat
  | Int.ofNat k => x k
  | Int.negSucc _ => 0

@[simp] theorem seqAt_ofNat (x : Nat -> Nat) (k : Nat) : seqAt x (Int.ofNat k) = x k := rfl

@[simp] theorem seqAt_natCast (x : Nat -> Nat) (k : Nat) : seqAt x (k : Int) = x k := rfl

@[simp] theorem seqAt_negSucc (x : Nat -> Nat) (k : Nat) : seqAt x (Int.negSucc k) = 0 := rfl

theorem seqAt_neg_of_neg {x : Nat -> Nat} {m : Int} (hm : m < 0) : seqAt x m = 0 := by
  cases m with
  | ofNat k => exact absurd hm (by simp)
  | negSucc k => rfl

/-- The symmetric bilinear "synchronization form" on the integer zero extension. -/
def syncForm (x y : Nat -> Nat) (m n : Int) : Nat :=
  seqAt x m * seqAt y n + seqAt x n * seqAt y m

theorem syncForm_symm (x y : Nat -> Nat) (m n : Int) :
    syncForm x y m n = syncForm x y n m := by
  unfold syncForm
  exact Nat.add_comm _ _

/-- The single-step extension of `PartiallySynchronized` to `Int` indices. -/
theorem syncForm_step {x y : Nat -> Nat} (hx : PartiallySynchronized x y) :
    forall m n : Int, n <= m ->
      syncForm x y m n >= syncForm x y (m + 1) (n - 1) := by
  intro m n hnm
  cases n with
  | negSucc n' =>
      have h1 : seqAt x (Int.negSucc n') = 0 := rfl
      have h2 : seqAt y (Int.negSucc n') = 0 := rfl
      have h3 : (Int.negSucc n' - 1) < 0 := by omega
      have h4 : seqAt x (Int.negSucc n' - 1) = 0 := seqAt_neg_of_neg h3
      have h5 : seqAt y (Int.negSucc n' - 1) = 0 := seqAt_neg_of_neg h3
      simp [syncForm, h1, h2, h4, h5]
  | ofNat n' =>
      cases m with
      | negSucc m' =>
          exfalso
          simp only [Int.ofNat_eq_natCast] at hnm
          have : Int.negSucc m' < 0 := Int.negSucc_lt_zero m'
          have hle : (0:Int) <= (n' : Int) := Int.natCast_nonneg n'
          omega
      | ofNat m' =>
          simp only [Int.ofNat_eq_natCast] at hnm ⊢
          have hnm' : n' <= m' := by exact_mod_cast hnm
          cases n' with
          | zero =>
              have hz1 : seqAt x (((0:Nat):Int) - 1) = 0 :=
                seqAt_neg_of_neg (by norm_num)
              have hz2 : seqAt y (((0:Nat):Int) - 1) = 0 :=
                seqAt_neg_of_neg (by norm_num)
              simp only [syncForm, hz1, hz2, Nat.mul_zero, Nat.zero_mul, Nat.add_zero,
                Nat.zero_add, seqAt_natCast]
              exact Nat.zero_le _
          | succ k =>
              have hcore := hx m' (k + 1) hnm'
              have heq1 : (((k + 1 : Nat) : Int) - 1 : Int) = (k : Int) := by push_cast; ring
              have heq2 : (((m' : Nat) : Int) + 1 : Int) = ((m' + 1 : Nat) : Int) := by
                push_cast; ring
              rw [heq1, heq2]
              simp only [syncForm, seqAt_natCast]
              have hp1 : prevCoeff y (k + 1) = y k := rfl
              have hp2 : prevCoeff x (k + 1) = x k := rfl
              rw [hp1, hp2] at hcore
              omega

/-! ## Balance monotonicity for a single log-concave, no-internal-zero kernel -/

/--
For a log-concave sequence `z` with no internal zeros, moving a pair of
indices with fixed sum away from the diagonal (`a >= b`, one step further
apart) can only decrease the product `z a * z b`.  This is the single-sequence
specialization of the partial-synchronicity step, reusing the off-diagonal
propagation lemma from `PartialSynchronization.lean` applied to `x = y = z`.
-/
theorem z_balanced_step {z : Nat -> Nat} (hz : LogConcave z) (hznoz : NoInternalZeros z)
    {a b : Nat} (hba : b <= a) (hb1 : 1 <= b) :
    z (a + 1) * z (b - 1) <= z a * z b := by
  by_cases hzb : 0 < z b
  · have hcross : forall k, SecondSyncCross z z k := by
      intro k
      have h := hz k
      unfold SecondSyncCross
      rw [Nat.mul_comm (z (k + 1)) (prevCoeff z k)]
      exact h
    exact sync_offDiagonal_second_of_pos hz hcross hznoz hb1 hba hzb
  · have hzb0 : z b = 0 := Nat.eq_zero_of_not_pos hzb
    by_cases hprefix : z (b - 1) = 0
    · rw [hprefix, hzb0]
      simp
    · have hbpos : 0 < z (b - 1) := Nat.pos_of_ne_zero hprefix
      have haz : z (a + 1) = 0 := by
        by_contra hne
        have hapos : 0 < z (a + 1) := Nat.pos_of_ne_zero hne
        have hbad := hznoz (b - 1) b (a + 1) (by omega) (by omega) hbpos hapos
        omega
      rw [haz, hzb0]
      simp

/-! ## The core combinatorial closure lemma -/

/--
Given a "defect" bilinear form `g` that is nonnegative on the diagonal `l <= k`
and antisymmetric via `g k l = - g (l - 1) (k + 1)`, and a log-concave,
no-internal-zero kernel `z`, the signed double sum
`sum_{k,l} z_k z_l g(k,l)` over any square `[0,N] x [0,N]` is nonnegative.

This is the combinatorial heart of Hu-Wang-Zhao-Zhao Theorem 3.7: splitting
the square into the diagonal region `l <= k` (where every term is already
nonnegative) and the strictly upper region `k < l` (where antisymmetry plus
the balance monotonicity of `z` bounds it below by minus the same diagonal
sum, up to a nonnegative boundary correction).
-/
theorem sync_double_sum_nonneg {z : Nat -> Nat} (hz : LogConcave z) (hznoz : NoInternalZeros z)
    (g : Nat -> Nat -> Int)
    (hg1 : forall k l, l <= k -> 0 <= g k l)
    (hg2 : forall k l, 1 <= l -> g k l = - g (l - 1) (k + 1))
    (N : Nat) :
    0 <= ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
      (z k : Int) * (z l : Int) * g k l := by
  classical
  set T : Nat -> Nat -> Int := fun k l => (z k : Int) * (z l : Int) * g k l with hTdef
  -- The two "self-consistency" boundary vanishings coming from antisymmetry.
  have hzero : forall l : Nat, g l (l + 1) = 0 := by
    intro l
    have h := hg2 l (l + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h
    omega
  -- Split each term by whether `l <= k` or `k < l`.
  have hsplit : forall k l : Nat, T k l =
      (if l <= k then T k l else 0) + (if k < l then T k l else 0) := by
    intro k l
    by_cases h : l <= k
    · have hnlt : ¬ k < l := by omega
      simp [h, hnlt]
    · have hlt : k < l := by omega
      simp [h, hlt]
  have hSsplit :
      (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1), T k l) =
      (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
          (if l <= k then T k l else 0)) +
      (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
          (if k < l then T k l else 0)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    exact hsplit k l
  -- Rewrite the diagonal part as a triangular sum, and package it as `A`.
  set A : Nat -> Int := fun k => ∑ l ∈ Finset.range (k + 1), T k l with hAdef
  have hS1 :
      (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
          (if l <= k then T k l else 0)) =
      ∑ k ∈ Finset.range (N + 1), A k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← Finset.sum_filter]
    have : (Finset.range (N + 1)).filter (fun l => l <= k) = Finset.range (k + 1) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [this]
  -- Swap order of summation on the strict upper part, then rewrite by column.
  have hS2comm :
      (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
          (if k < l then T k l else 0)) =
      (∑ l ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          (if k < l then T k l else 0)) :=
    Finset.sum_comm
  have hS2 :
      (∑ l ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          (if k < l then T k l else 0)) =
      ∑ l ∈ Finset.range (N + 1), ∑ k ∈ Finset.range l, T k l := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mem_range] at hl
    rw [← Finset.sum_filter]
    have : (Finset.range (N + 1)).filter (fun k => k < l) = Finset.range l := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [this]
  -- Peel off the `l = 0` term of the column sum (it is an empty inner sum).
  have hS2peel :
      (∑ l ∈ Finset.range (N + 1), ∑ k ∈ Finset.range l, T k l) =
      ∑ l ∈ Finset.range N, ∑ k ∈ Finset.range (l + 1), T k (l + 1) := by
    rw [Finset.sum_range_succ']
    simp
  -- The per-column lower bound, using antisymmetry, the top-term vanishing,
  -- and the balance monotonicity of `z`.
  have hcol : forall l : Nat,
      (-(A l) + (z l : Int) * (z 0 : Int) * g l 0) <=
        ∑ k ∈ Finset.range (l + 1), T k (l + 1) := by
    intro l
    have hrw : forall k, T k (l + 1) = - ((z k : Int) * (z (l + 1) : Int) * g l (k + 1)) := by
      intro k
      have h2 := hg2 k (l + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h2
      simp only [hTdef, h2]
      ring
    have hTl1 :
        (∑ k ∈ Finset.range (l + 1), T k (l + 1)) =
          - ∑ k ∈ Finset.range (l + 1), (z k : Int) * (z (l + 1) : Int) * g l (k + 1) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun k _ => hrw k)
    have hftop :
        (∑ k ∈ Finset.range (l + 1), (z k : Int) * (z (l + 1) : Int) * g l (k + 1)) =
          ∑ k ∈ Finset.range l, (z k : Int) * (z (l + 1) : Int) * g l (k + 1) := by
      rw [Finset.sum_range_succ, hzero l]
      ring
    have hfterm : forall k, k < l ->
        (z k : Int) * (z (l + 1) : Int) * g l (k + 1) <=
          (z l : Int) * (z (k + 1) : Int) * g l (k + 1) := by
      intro k hk
      have hba : k + 1 <= l := by omega
      have hstep := z_balanced_step hz hznoz hba (show 1 <= k + 1 by omega)
      have heq : (k + 1) - 1 = k := by omega
      rw [heq] at hstep
      have hgnn : (0:Int) <= g l (k + 1) := hg1 l (k + 1) (by omega)
      have hcast : ((z (l + 1) : Int) * (z k : Int)) <= ((z l : Int) * (z (k + 1) : Int)) := by
        exact_mod_cast hstep
      calc (z k : Int) * (z (l + 1) : Int) * g l (k + 1)
          = ((z (l + 1) : Int) * (z k : Int)) * g l (k + 1) := by ring
        _ <= ((z l : Int) * (z (k + 1) : Int)) * g l (k + 1) :=
            mul_le_mul_of_nonneg_right hcast hgnn
        _ = (z l : Int) * (z (k + 1) : Int) * g l (k + 1) := by ring
    have hfsum_le :
        (∑ k ∈ Finset.range l, (z k : Int) * (z (l + 1) : Int) * g l (k + 1)) <=
          ∑ k ∈ Finset.range l, (z l : Int) * (z (k + 1) : Int) * g l (k + 1) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.mem_range] at hk
      exact hfterm k hk
    have hAeq : A l = ∑ i ∈ Finset.range (l + 1), (z l : Int) * (z i : Int) * g l i := by
      simp only [hAdef, hTdef]
    have hshift :
        (∑ k ∈ Finset.range l, (z l : Int) * (z (k + 1) : Int) * g l (k + 1)) =
          A l - (z l : Int) * (z 0 : Int) * g l 0 := by
      have hpeel := Finset.sum_range_succ' (fun i => (z l : Int) * (z i : Int) * g l i) l
      rw [hAeq, hpeel]
      ring
    have hfbound :
        (∑ k ∈ Finset.range (l + 1), (z k : Int) * (z (l + 1) : Int) * g l (k + 1)) <=
          A l - (z l : Int) * (z 0 : Int) * g l 0 := by
      rw [hftop]
      calc (∑ k ∈ Finset.range l, (z k : Int) * (z (l + 1) : Int) * g l (k + 1))
          <= ∑ k ∈ Finset.range l, (z l : Int) * (z (k + 1) : Int) * g l (k + 1) := hfsum_le
        _ = A l - (z l : Int) * (z 0 : Int) * g l 0 := hshift
    rw [hTl1]
    linarith [hfbound]
  have hS2boundsum :
      (∑ l ∈ Finset.range N, (-(A l) + (z l : Int) * (z 0 : Int) * g l 0)) <=
        ∑ l ∈ Finset.range N, ∑ k ∈ Finset.range (l + 1), T k (l + 1) := by
    apply Finset.sum_le_sum
    intro l _
    exact hcol l
  have hS2sum_eq :
      (∑ l ∈ Finset.range N, (-(A l) + (z l : Int) * (z 0 : Int) * g l 0)) =
        -(∑ l ∈ Finset.range N, A l) + (z 0 : Int) * ∑ l ∈ Finset.range N, (z l : Int) * g l 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hS2final :
      (-(∑ l ∈ Finset.range N, A l) +
          (z 0 : Int) * ∑ l ∈ Finset.range N, (z l : Int) * g l 0) <=
        ∑ l ∈ Finset.range (N + 1), ∑ k ∈ Finset.range l, T k l := by
    rw [hS2peel, ← hS2sum_eq]
    exact hS2boundsum
  have hS1peel : (∑ k ∈ Finset.range (N + 1), A k) =
      (∑ k ∈ Finset.range N, A k) + A N :=
    Finset.sum_range_succ A N
  have hAN_nonneg : (0:Int) <= A N := by
    apply Finset.sum_nonneg
    intro l hl
    rw [Finset.mem_range] at hl
    have hgnn : (0:Int) <= g N l := hg1 N l (by omega)
    have h1 : (0:Int) <= (z N : Int) := Int.natCast_nonneg _
    have h2 : (0:Int) <= (z l : Int) := Int.natCast_nonneg _
    simp only [hTdef]
    positivity
  have hZsum_nonneg : (0:Int) <= (z 0 : Int) * ∑ l ∈ Finset.range N, (z l : Int) * g l 0 := by
    apply mul_nonneg (Int.natCast_nonneg _)
    apply Finset.sum_nonneg
    intro l _
    exact mul_nonneg (Int.natCast_nonneg _) (hg1 l 0 (by omega))
  have hfinal :
      (0:Int) <= A N + (z 0 : Int) * ∑ l ∈ Finset.range N, (z l : Int) * g l 0 :=
    add_nonneg hAN_nonneg hZsum_nonneg
  calc (0:Int) <= A N + (z 0 : Int) * ∑ l ∈ Finset.range N, (z l : Int) * g l 0 := hfinal
    _ = ((∑ k ∈ Finset.range N, A k) + A N) +
          (-(∑ l ∈ Finset.range N, A l) +
            (z 0 : Int) * ∑ l ∈ Finset.range N, (z l : Int) * g l 0) := by ring
    _ <= (∑ k ∈ Finset.range (N + 1), A k) +
          ∑ l ∈ Finset.range (N + 1), ∑ k ∈ Finset.range l, T k l := by
        rw [hS1peel]
        linarith [hS2final]
    _ = (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
            (if l <= k then T k l else 0)) +
          (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
            (if k < l then T k l else 0)) := by
        rw [hS1, hS2comm, hS2]
    _ = ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1), T k l := hSsplit.symm

/-! ## Bridging `coefficientConvolution` to the `Int`-indexed double sum -/

/-- A fixed function's list-sum over `List.range n` agrees with its Finset sum. -/
private theorem list_range_map_sum_eq_finset_sum (f : Nat -> Nat) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

/-- `coefficientConvolution` rewritten as a `Finset.sum`. -/
theorem coefficientConvolution_eq_finset_sum (x y : Nat -> Nat) (q : Nat) :
    coefficientConvolution x y q = ∑ i ∈ Finset.range (q + 1), x i * y (q - i) := by
  unfold coefficientConvolution
  exact list_range_map_sum_eq_finset_sum _ _

/-- Extending the convolution sum out to any larger window `N >= r` only adds
zero terms, once the right factor is read off through the `Int` zero
extension `seqAt`. -/
theorem cc_eq_seqAt_sum {z a : Nat -> Nat} {r N : Nat} (hr : r <= N) :
    ∑ k ∈ Finset.range (N + 1), (z k : Int) * (seqAt a ((r : Int) - (k : Int))) =
      (coefficientConvolution z a r : Int) := by
  have hsub : Finset.range (r + 1) ⊆ Finset.range (N + 1) :=
    Finset.range_subset_range.mpr (by omega)
  have hzero : forall k : Nat, k ∈ Finset.range (N + 1) -> k ∉ Finset.range (r + 1) ->
      (z k : Int) * (seqAt a ((r : Int) - (k : Int))) = 0 := by
    intro k _hkN hkr
    rw [Finset.mem_range] at hkr
    push_neg at hkr
    have hneg : (r : Int) - (k : Int) < 0 := by omega
    rw [seqAt_neg_of_neg hneg]
    ring
  have hEq := (Finset.sum_subset hsub hzero).symm
  rw [hEq, coefficientConvolution_eq_finset_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hcast : (r : Int) - (i : Int) = ((r - i : Nat) : Int) := by omega
  rw [hcast, seqAt_natCast]

/-- A rectangular double sum of a zero-extended product of shifted sequences
collapses to a plain product of two convolutions. -/
theorem sum_seqAt_prod_eq {z a b : Nat -> Nat} {N r s : Nat} (hr : r <= N) (hs : s <= N) :
    ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
      (z k : Int) * (z l : Int) * (seqAt a ((r : Int) - (k : Int))) *
        (seqAt b ((s : Int) - (l : Int))) =
    (coefficientConvolution z a r : Int) * (coefficientConvolution z b s : Int) := by
  have hfact : forall k l : Nat,
      (z k : Int) * (z l : Int) * (seqAt a ((r : Int) - (k : Int))) *
          (seqAt b ((s : Int) - (l : Int))) =
      ((z k : Int) * (seqAt a ((r : Int) - (k : Int)))) *
        ((z l : Int) * (seqAt b ((s : Int) - (l : Int)))) := by
    intro k l; ring
  simp_rw [hfact]
  rw [← Finset.sum_mul_sum]
  rw [cc_eq_seqAt_sum hr, cc_eq_seqAt_sum hs]

/-- Generic 2-dimensional splitting of a `Finset.sum` of a difference. -/
private theorem finset_sum2_sub_distrib {N : Nat} (F G : Nat -> Nat -> Int) :
    (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1), (F k l - G k l)) =
    (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1), F k l) -
    (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1), G k l) := by
  have h1 : forall k, (∑ l ∈ Finset.range (N + 1), (F k l - G k l)) =
      (∑ l ∈ Finset.range (N + 1), F k l) - (∑ l ∈ Finset.range (N + 1), G k l) := by
    intro k
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp_rw [h1]
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Expanding a rectangular double sum of the symmetric `syncForm` bilinear
form, shifted by two window parameters `p, q`, into the sum of the two cross
products of convolutions. -/
theorem expand_syncForm_double_sum {x y z : Nat -> Nat} {N p q : Nat}
    (hp : p <= N) (hq : q <= N) :
    ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
      (z k : Int) * (z l : Int) * (syncForm x y ((p : Int) - (k : Int)) ((q : Int) - (l : Int))
        : Int) =
    (coefficientConvolution z x p : Int) * (coefficientConvolution z y q : Int) +
    (coefficientConvolution z x q : Int) * (coefficientConvolution z y p : Int) := by
  have hterm : forall k l : Nat,
      (z k : Int) * (z l : Int) *
          (syncForm x y ((p : Int) - (k : Int)) ((q : Int) - (l : Int)) : Int) =
      (z k : Int) * (z l : Int) * (seqAt x ((p : Int) - (k : Int)) : Int) *
          (seqAt y ((q : Int) - (l : Int)) : Int) +
      (z k : Int) * (z l : Int) * (seqAt y ((p : Int) - (k : Int)) : Int) *
          (seqAt x ((q : Int) - (l : Int)) : Int) := by
    intro k l
    unfold syncForm
    push_cast
    ring
  have hsplit :
      (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        ((z k : Int) * (z l : Int) * (seqAt x ((p : Int) - (k : Int)) : Int) *
            (seqAt y ((q : Int) - (l : Int)) : Int) +
          (z k : Int) * (z l : Int) * (seqAt y ((p : Int) - (k : Int)) : Int) *
            (seqAt x ((q : Int) - (l : Int)) : Int))) =
      (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        (z k : Int) * (z l : Int) * (seqAt x ((p : Int) - (k : Int)) : Int) *
          (seqAt y ((q : Int) - (l : Int)) : Int)) +
      (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        (z k : Int) * (z l : Int) * (seqAt y ((p : Int) - (k : Int)) : Int) *
          (seqAt x ((q : Int) - (l : Int)) : Int)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_add_distrib]
  simp_rw [hterm]
  rw [hsplit, sum_seqAt_prod_eq (z := z) (a := x) (b := y) hp hq,
    sum_seqAt_prod_eq (z := z) (a := y) (b := x) hp hq]
  ring

/-! ## The defect bilinear form for the diagonal closure instance -/

/-- The diagonal-instance defect form: comparing the balanced pair `(d-k,d-l)`
against the pair `(d+1-l,d-1-k)` obtained by the one-step imbalance move. -/
def defectG (x y : Nat -> Nat) (d k l : Nat) : Int :=
  (syncForm x y ((d : Int) - (k : Int)) ((d : Int) - (l : Int)) : Int) -
  (syncForm x y ((d : Int) + 1 - (l : Int)) ((d : Int) - 1 - (k : Int)) : Int)

theorem defectG_nonneg_of_le {x y : Nat -> Nat} (hx : PartiallySynchronized x y)
    (d : Nat) {k l : Nat} (hlk : l <= k) : 0 <= defectG x y d k l := by
  have hmn : (d : Int) - (k : Int) <= (d : Int) - (l : Int) := by
    have hkl : (l : Int) <= (k : Int) := by exact_mod_cast hlk
    omega
  have hstep := syncForm_step hx ((d : Int) - (l : Int)) ((d : Int) - (k : Int)) hmn
  have heq1 : ((d : Int) - (l : Int)) + 1 = (d : Int) + 1 - (l : Int) := by ring
  have heq2 : ((d : Int) - (k : Int)) - 1 = (d : Int) - 1 - (k : Int) := by ring
  rw [heq1, heq2] at hstep
  have hsymm := syncForm_symm x y ((d : Int) - (k : Int)) ((d : Int) - (l : Int))
  have hNat : syncForm x y ((d : Int) + 1 - (l : Int)) ((d : Int) - 1 - (k : Int)) <=
      syncForm x y ((d : Int) - (k : Int)) ((d : Int) - (l : Int)) := by
    rw [hsymm]; exact hstep
  have hInt : (syncForm x y ((d : Int) + 1 - (l : Int)) ((d : Int) - 1 - (k : Int)) : Int) <=
      (syncForm x y ((d : Int) - (k : Int)) ((d : Int) - (l : Int)) : Int) := by
    exact_mod_cast hNat
  unfold defectG
  omega

theorem defectG_antisymm (x y : Nat -> Nat) (d : Nat) {k l : Nat} (hl : 1 <= l) :
    defectG x y d k l = - defectG x y d (l - 1) (k + 1) := by
  unfold defectG
  have hl' : ((l - 1 : Nat) : Int) = (l : Int) - 1 := by omega
  have hk' : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by push_cast; ring
  rw [hl', hk']
  have e1 : (d : Int) - ((l : Int) - 1) = (d : Int) + 1 - (l : Int) := by ring
  have e2 : (d : Int) - ((k : Int) + 1) = (d : Int) - 1 - (k : Int) := by ring
  have e3 : (d : Int) + 1 - ((k : Int) + 1) = (d : Int) - (k : Int) := by ring
  have e4 : (d : Int) - 1 - ((l : Int) - 1) = (d : Int) - (l : Int) := by ring
  rw [e1, e2, e3, e4]
  ring

/-! ## The diagonal instance of the convolution-closure theorem -/

/--
Hu-Wang-Zhao-Zhao Theorem 3.7, diagonal instance: if `x ~_p y` and `z` is a
log-concave, no-internal-zero kernel, the diagonal partial-synchronicity
inequality holds for the convolutions `z * x` and `z * y` at every degree
`d >= 1`.  This is exactly the instance needed for the mixed-term cross
inequality `cross_d >= 0`.
-/
theorem partiallySynchronized_convolution_diagonal
    {x y z : Nat -> Nat} (hx : PartiallySynchronized x y) (hz : LogConcave z)
    (hznoz : NoInternalZeros z) {d : Nat} (hd : 1 <= d) :
    2 * coefficientConvolution z x d * coefficientConvolution z y d >=
      coefficientConvolution z x (d + 1) * coefficientConvolution z y (d - 1) +
      coefficientConvolution z x (d - 1) * coefficientConvolution z y (d + 1) := by
  set N := d + 1 with hNdef
  have hgnonneg : forall k l, l <= k -> 0 <= defectG x y d k l :=
    fun k l hlk => defectG_nonneg_of_le hx d hlk
  have hganti : forall k l, 1 <= l -> defectG x y d k l = - defectG x y d (l - 1) (k + 1) :=
    fun k l hl => defectG_antisymm x y d hl
  have hsum := sync_double_sum_nonneg hz hznoz (defectG x y d) hgnonneg hganti N
  have hcast1 : (d : Int) - 1 = ((d - 1 : Nat) : Int) := by omega
  have hcast2 : (d : Int) + 1 = ((d + 1 : Nat) : Int) := by push_cast; ring
  have hterm2 : forall k l : Nat,
      syncForm x y ((d : Int) + 1 - (l : Int)) ((d : Int) - 1 - (k : Int)) =
      syncForm x y (((d - 1 : Nat) : Int) - (k : Int)) (((d + 1 : Nat) : Int) - (l : Int)) := by
    intro k l
    rw [syncForm_symm x y ((d : Int) + 1 - (l : Int)) ((d : Int) - 1 - (k : Int))]
    rw [hcast1, hcast2]
  have hterm : forall k l : Nat,
      (z k : Int) * (z l : Int) * defectG x y d k l =
      (z k : Int) * (z l : Int) *
          (syncForm x y ((d : Int) - (k : Int)) ((d : Int) - (l : Int)) : Int) -
      (z k : Int) * (z l : Int) *
          (syncForm x y (((d - 1 : Nat) : Int) - (k : Int)) (((d + 1 : Nat) : Int) - (l : Int))
            : Int) := by
    intro k l
    unfold defectG
    rw [hterm2 k l]
    push_cast
    ring
  have hsplit2 :
      (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        (z k : Int) * (z l : Int) * defectG x y d k l) =
      (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        (z k : Int) * (z l : Int) *
          (syncForm x y ((d : Int) - (k : Int)) ((d : Int) - (l : Int)) : Int)) -
      (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        (z k : Int) * (z l : Int) *
          (syncForm x y (((d - 1 : Nat) : Int) - (k : Int)) (((d + 1 : Nat) : Int) - (l : Int))
            : Int)) := by
    simp_rw [hterm]
    exact finset_sum2_sub_distrib _ _
  have hA := expand_syncForm_double_sum (x := x) (y := y) (z := z) (N := N) (p := d) (q := d)
    (by omega) (by omega)
  have hB := expand_syncForm_double_sum (x := x) (y := y) (z := z) (N := N)
    (p := d - 1) (q := d + 1) (by omega) (by omega)
  have hexpand :
      (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        (z k : Int) * (z l : Int) * defectG x y d k l) =
      (2 * coefficientConvolution z x d * coefficientConvolution z y d : Int) -
      ((coefficientConvolution z x (d + 1) * coefficientConvolution z y (d - 1) : Int) +
       (coefficientConvolution z x (d - 1) * coefficientConvolution z y (d + 1) : Int)) := by
    rw [hsplit2, hA, hB]
    ring
  rw [hexpand] at hsum
  have hfinal :
      (coefficientConvolution z x (d + 1) * coefficientConvolution z y (d - 1) +
        coefficientConvolution z x (d - 1) * coefficientConvolution z y (d + 1) : Int) <=
      (2 * coefficientConvolution z x d * coefficientConvolution z y d : Int) := by
    linarith
  exact_mod_cast hfinal

end ThetaNNNOne
