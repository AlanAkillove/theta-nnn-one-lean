import Mathlib.Tactic.Ring
import ThetaNNNOne.Coefficients
import ThetaNNNOne.DefectCount
import ThetaNNNOne.TailConvolution

/-!
# Algebraic generating-function identities

Manuscript: `A = (1+f)^3`.  In coefficients,
`A n d = tripleConvolution (onePlusF n) d`.
-/

namespace ThetaNNNOne

namespace DualModel

private def ind (k : Nat) : Nat := if k = 0 then 1 else 0

private theorem ind_mul_left (y : Nat → Nat) (q : Nat) :
    coefficientConvolution ind y q = y q := by
  unfold coefficientConvolution ind
  rw [List.range_succ_eq_map (n := q), List.map_cons, List.sum_cons]
  simp only [↓reduceIte, Nat.one_mul, Nat.sub_zero]
  have hrest :
      (((List.range q).map Nat.succ).map fun i =>
        (if i = 0 then 1 else 0) * y (q - i)).sum = 0 := by
    refine List.sum_eq_zero ?_
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    simp
  omega

private theorem ind_mul_right (x : Nat → Nat) (q : Nat) :
    coefficientConvolution x ind q = x q := by
  unfold coefficientConvolution ind
  rw [List.range_succ (n := q), List.map_append, List.sum_append]
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.sub_self]
  have htail :
      ((List.range q).map fun i => x i * (if q - i = 0 then 1 else 0)).sum = 0 := by
    refine List.sum_eq_zero ?_
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
    have : i < q := List.mem_range.mp hi
    have : q - i ≠ 0 := by omega
    simp [this]
  rw [htail]
  simp

private theorem ind_mul_ind (q : Nat) :
    coefficientConvolution ind ind q = ind q :=
  ind_mul_left ind q

private theorem onePlusF_eq_ind_add_f (n : Nat) :
    onePlusF n = fun k => ind k + fCoeff n k := by
  funext k
  simpa [ind] using onePlusF_eq_indicator_add_fCoeff n k

private theorem coeff_mul_const_right (c : Nat) (x y : Nat → Nat) (q : Nat) :
    coefficientConvolution x (fun i => c * y i) q =
      c * coefficientConvolution x y q := by
  unfold coefficientConvolution
  induction List.range (q + 1) with
  | nil => simp
  | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_left_comm c, ih]

/-- `(1+f)^2 = 1 + 2f + f^2`. -/
theorem onePlusF_sq (n q : Nat) :
    coefficientConvolution (onePlusF n) (onePlusF n) q =
      ind q + 2 * fCoeff n q +
        coefficientConvolution (fCoeff n) (fCoeff n) q := by
  rw [onePlusF_eq_ind_add_f]
  rw [coefficientConvolution_add_left, coefficientConvolution_add_right,
    coefficientConvolution_add_right]
  rw [ind_mul_ind, ind_mul_left, ind_mul_right]
  simp only [ind]
  ring

/-- `R = 3 + 3f + f^2`. -/
theorem R_eq_three_ind_add_three_f_add_ff (n k : Nat) :
    R n k =
      3 * ind k + 3 * fCoeff n k +
        coefficientConvolution (fCoeff n) (fCoeff n) k := by
  by_cases hk : k = 0
  · subst hk
    simp [R, coefficientConvolution, ind, fCoeff]
  · simp [R, hk, U, c, ind, coefficientConvolution]
    ring

private theorem expand_onePlusF_cubed (n d : Nat) :
    coefficientConvolution (onePlusF n)
        (fun q => ind q + 2 * fCoeff n q +
          coefficientConvolution (fCoeff n) (fCoeff n) q) d =
      ind d + 3 * fCoeff n d +
        3 * coefficientConvolution (fCoeff n) (fCoeff n) d +
          coefficientConvolution (fCoeff n)
            (coefficientConvolution (fCoeff n) (fCoeff n)) d := by
  rw [onePlusF_eq_ind_add_f]
  set ff := coefficientConvolution (fCoeff n) (fCoeff n)
  set rhs : Nat → Nat := fun q => ind q + 2 * fCoeff n q + ff q
  have hrs : rhs = fun q => ind q + (2 * fCoeff n q + ff q) := by
    funext q; simp [rhs]; ring
  rw [coefficientConvolution_add_left, hrs]
  have h1 : coefficientConvolution ind
      (fun q => ind q + (2 * fCoeff n q + ff q)) d =
      ind d + 2 * fCoeff n d + ff d := by
    rw [coefficientConvolution_add_right, ind_mul_ind]
    rw [coefficientConvolution_add_right, coeff_mul_const_right, ind_mul_left, ind_mul_left]
    ring
  have h2 : coefficientConvolution (fCoeff n)
      (fun q => ind q + (2 * fCoeff n q + ff q)) d =
      fCoeff n d + 2 * ff d + coefficientConvolution (fCoeff n) ff d := by
    rw [coefficientConvolution_add_right, ind_mul_right]
    rw [coefficientConvolution_add_right, coeff_mul_const_right]
    ring
  rw [h1, h2]
  ring

private theorem expand_A (n d : Nat) :
    A n d =
      ind d + 3 * fCoeff n d +
        3 * coefficientConvolution (fCoeff n) (fCoeff n) d +
          coefficientConvolution (fCoeff n)
            (coefficientConvolution (fCoeff n) (fCoeff n)) d := by
  have hA : A n d = ind d + coefficientConvolution (fCoeff n) (R n) d := by
    simp only [A, ind, coefficientConvolution]
  rw [hA]
  have hR :
      coefficientConvolution (fCoeff n) (R n) d =
        coefficientConvolution (fCoeff n)
          (fun k => 3 * ind k + 3 * fCoeff n k +
            coefficientConvolution (fCoeff n) (fCoeff n) k) d := by
    refine congrArg (fun y => coefficientConvolution (fCoeff n) y d) ?_
    funext k; exact R_eq_three_ind_add_three_f_add_ff n k
  rw [hR]
  set ff := coefficientConvolution (fCoeff n) (fCoeff n)
  have hrs : (fun k => 3 * ind k + 3 * fCoeff n k + ff k) =
      fun k => 3 * ind k + (3 * fCoeff n k + ff k) := by
    funext k; ring
  rw [hrs, coefficientConvolution_add_right, coeff_mul_const_right, ind_mul_right]
  rw [coefficientConvolution_add_right, coeff_mul_const_right]
  ring

/-- Manuscript identity: `A = (1+f)^3` as coefficients. -/
theorem A_eq_triple_onePlusF (n d : Nat) :
    A n d = tripleConvolution (onePlusF n) d := by
  unfold tripleConvolution
  have hcongr :
      coefficientConvolution (onePlusF n)
          (coefficientConvolution (onePlusF n) (onePlusF n)) d =
        coefficientConvolution (onePlusF n)
          (fun q => ind q + 2 * fCoeff n q +
            coefficientConvolution (fCoeff n) (fCoeff n) q) d := by
    refine congrArg (fun y => coefficientConvolution (onePlusF n) y d) ?_
    funext q; exact onePlusF_sq n q
  rw [hcongr, expand_onePlusF_cubed, expand_A]

/-- Shifted form of `n + f`. -/
def nPlusF (n k : Nat) : Nat :=
  (if k = 0 then n else 0) + fCoeff n k

theorem gCoeff_succ_eq_nPlusF (n k : Nat) :
    gCoeff n (k + 1) = nPlusF n k :=
  gCoeff_succ_eq n k

/-- Left convolution against `g = y(n+f)` shifts degree by one. -/
theorem coeff_conv_gCoeff_left (n : Nat) (z : Nat → Nat) (d : Nat) :
    coefficientConvolution (gCoeff n) z (d + 1) =
      coefficientConvolution (nPlusF n) z d := by
  unfold coefficientConvolution
  rw [List.range_succ_eq_map (n := d + 1), List.map_cons, List.sum_cons]
  have h0 : gCoeff n 0 * z (d + 1 - 0) = 0 := by simp [gCoeff]
  rw [h0, Nat.zero_add, List.map_map]
  refine congrArg List.sum <| List.map_congr_left fun j hj => ?_
  have : j < d + 1 := List.mem_range.mp hj
  simp only [Function.comp, gCoeff_succ_eq_nPlusF]
  have : d + 1 - (j + 1) = d - j := by omega
  rw [this]

/-- `(g*g)_{d+2} = ((n+f)*(n+f))_d`. -/
theorem gCoeff_sq_shift (n d : Nat) :
    coefficientConvolution (gCoeff n) (gCoeff n) (d + 2) =
      coefficientConvolution (nPlusF n) (nPlusF n) d := by
  have h1 := coeff_conv_gCoeff_left n (gCoeff n) (d + 1)
  change coefficientConvolution (gCoeff n) (gCoeff n) (d + 1 + 1) = _
  rw [h1]
  unfold coefficientConvolution
  rw [List.range_succ (n := d + 1), List.map_append, List.sum_append]
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.sub_self]
  have hlast : nPlusF n (d + 1) * gCoeff n 0 = 0 := by simp [gCoeff]
  rw [hlast, Nat.add_zero]
  refine congrArg List.sum <| List.map_congr_left fun i hi => ?_
  have : i ≤ d := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
  have : d + 1 - i = (d - i) + 1 := by omega
  simp only [this, gCoeff_succ_eq_nPlusF]

private theorem gCoeff_sq_zero (n : Nat) :
    coefficientConvolution (gCoeff n) (gCoeff n) 0 = 0 := by
  simp [coefficientConvolution, gCoeff]

private theorem gCoeff_sq_one (n : Nat) :
    coefficientConvolution (gCoeff n) (gCoeff n) 1 = 0 := by
  unfold coefficientConvolution
  have hr : List.range 2 = [0, 1] := by decide
  simp [hr, gCoeff]

/-- If `z_0 = z_1 = 0` and `z_{j+2} = w_j`, then `(x*z)_{k+2} = (x*w)_k`. -/
private theorem coeff_conv_right_shift2 (x z w : Nat → Nat)
    (hz0 : z 0 = 0) (hz1 : z 1 = 0) (hz : ∀ j, z (j + 2) = w j) (k : Nat) :
    coefficientConvolution x z (k + 2) = coefficientConvolution x w k := by
  unfold coefficientConvolution
  have hr : List.range (k + 3) = List.range (k + 1) ++ [k + 1, k + 2] := by
    calc
      List.range (k + 3) = List.range (k + 2) ++ [k + 2] := List.range_succ
      _ = List.range (k + 1) ++ [k + 1] ++ [k + 2] := by rw [List.range_succ]
      _ = List.range (k + 1) ++ [k + 1, k + 2] := by simp [List.append_assoc]
  rw [hr, List.map_append, List.sum_append]
  have htail :
      (List.map (fun i => x i * z (k + 2 - i)) [k + 1, k + 2]).sum = 0 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have h1 : k + 2 - (k + 1) = 1 := by omega
    have h0 : k + 2 - (k + 2) = 0 := by omega
    simp [h1, hz0, hz1]
  rw [htail, Nat.add_zero]
  refine congrArg List.sum <| List.map_congr_left fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
  have : k + 2 - i = (k - i) + 2 := by omega
  rw [this, hz]

/-- `g³` at degree `k+3` equals `(n+f)³` at degree `k`. -/
theorem gCoeff_cubed_shift (n k : Nat) :
    tripleConvolution (gCoeff n) (k + 3) =
      tripleConvolution (nPlusF n) k := by
  unfold tripleConvolution
  have h1 :=
    coeff_conv_gCoeff_left n (coefficientConvolution (gCoeff n) (gCoeff n)) (k + 2)
  change coefficientConvolution (gCoeff n)
      (coefficientConvolution (gCoeff n) (gCoeff n)) (k + 2 + 1) = _
  rw [h1]
  exact coeff_conv_right_shift2 (nPlusF n)
    (coefficientConvolution (gCoeff n) (gCoeff n))
    (coefficientConvolution (nPlusF n) (nPlusF n))
    (gCoeff_sq_zero n) (gCoeff_sq_one n) (gCoeff_sq_shift n) k

/-! ## `B = y(n+f)^3 = y^{-2} g^3` (needs `1 ≤ n` for the `V` atom) -/

private theorem mul_pred_add_self (n a : Nat) (hn : 1 ≤ n) :
    3 * (n - 1) * a + 3 * a = 3 * n * a := by
  cases n with
  | zero => omega
  | succ n =>
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      ring

/-- For `k ≥ 0`, `T_{k+1} = [y^k](3n² + 3nf + f²)`. -/
theorem T_succ_eq (n k : Nat) (hn : 1 ≤ n) :
    T n (k + 1) =
      3 * n ^ 2 * ind k + 3 * n * fCoeff n k +
        coefficientConvolution (fCoeff n) (fCoeff n) k := by
  cases k with
  | zero =>
      -- T_1 = 3n² = 3n²·1 + 3n·0 + 0
      simp [T, V, U, c, coefficientConvolution, ind, fCoeff]
  | succ k =>
      -- T_{k+2} = V_{k+2} = U_{k+1} + 3(n-1)f_{k+1} (no 3n²y term)
      have hne : ¬ (k + 2 = 1) := by omega
      have hind : ind (k + 1) = 0 := by simp [ind]
      simp only [T, hne, ↓reduceIte, Nat.add_zero, V, U]
      rw [hind, Nat.mul_zero, Nat.zero_add]
      -- Goal: c + 3f + 3(n-1)f = 3n f + (f*f)
      have hnf := mul_pred_add_self n (fCoeff n (k + 1)) hn
      simp only [c, coefficientConvolution]
      -- LHS = (f*f) + 3f + 3(n-1)f = (f*f) + 3n f
      calc
        (List.map (fun i => fCoeff n i * fCoeff n (k + 1 - i))
              (List.range (k + 1 + 1))).sum +
            3 * fCoeff n (k + 1) + 3 * (n - 1) * fCoeff n (k + 1) =
          (List.map (fun i => fCoeff n i * fCoeff n (k + 1 - i))
              (List.range (k + 1 + 1))).sum +
            (3 * (n - 1) * fCoeff n (k + 1) + 3 * fCoeff n (k + 1)) := by
          ac_rfl
        _ =
          (List.map (fun i => fCoeff n i * fCoeff n (k + 1 - i))
              (List.range (k + 1 + 1))).sum + 3 * n * fCoeff n (k + 1) := by
          rw [hnf]
        _ =
          3 * n * fCoeff n (k + 1) +
            (List.map (fun i => fCoeff n i * fCoeff n (k + 1 - i))
              (List.range (k + 1 + 1))).sum := by
          ac_rfl

private theorem coeff_mul_const_left (c : Nat) (x y : Nat → Nat) (q : Nat) :
    coefficientConvolution (fun i => c * x i) y q =
      c * coefficientConvolution x y q := by
  unfold coefficientConvolution
  induction List.range (q + 1) with
  | nil => simp
  | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add, ← Nat.mul_assoc, ih]

private theorem nPlusF_eq (n j : Nat) :
    nPlusF n j = n * ind j + fCoeff n j := by
  simp only [nPlusF, ind]
  by_cases hj : j = 0 <;> simp [hj]

private theorem nPlusF_sq (n k : Nat) :
    coefficientConvolution (nPlusF n) (nPlusF n) k =
      n ^ 2 * ind k + 2 * n * fCoeff n k +
        coefficientConvolution (fCoeff n) (fCoeff n) k := by
  have hnPf : nPlusF n = fun j => n * ind j + fCoeff n j := by
    funext j; exact nPlusF_eq n j
  rw [hnPf]
  rw [coefficientConvolution_add_left, coefficientConvolution_add_right,
    coefficientConvolution_add_right]
  have hnn : coefficientConvolution (fun j => n * ind j) (fun j => n * ind j) k =
      n ^ 2 * ind k := by
    rw [coeff_mul_const_left, coeff_mul_const_right, ind_mul_ind]
    ring
  have hnf : coefficientConvolution (fun j => n * ind j) (fCoeff n) k =
      n * fCoeff n k := by
    rw [coeff_mul_const_left, ind_mul_left]
  have hfn : coefficientConvolution (fCoeff n) (fun j => n * ind j) k =
      n * fCoeff n k := by
    rw [coeff_mul_const_right, ind_mul_right]
  rw [hnn, hnf, hfn]
  ring

private theorem nPlusF_cubed (n k : Nat) :
    tripleConvolution (nPlusF n) k =
      n ^ 3 * ind k + 3 * n ^ 2 * fCoeff n k +
        3 * n * coefficientConvolution (fCoeff n) (fCoeff n) k +
          coefficientConvolution (fCoeff n)
            (coefficientConvolution (fCoeff n) (fCoeff n)) k := by
  unfold tripleConvolution
  have hnPf : nPlusF n = fun j => n * ind j + fCoeff n j := by
    funext j; exact nPlusF_eq n j
  set ff := coefficientConvolution (fCoeff n) (fCoeff n)
  have hsq := nPlusF_sq n
  have hcongr :
      coefficientConvolution (nPlusF n) (coefficientConvolution (nPlusF n) (nPlusF n)) k =
        coefficientConvolution (nPlusF n)
          (fun q => n ^ 2 * ind q + 2 * n * fCoeff n q + ff q) k := by
    refine congrArg (fun y => coefficientConvolution (nPlusF n) y k) ?_
    funext q; simpa [ff] using hsq q
  rw [hcongr, hnPf]
  set rhs : Nat → Nat := fun q => n ^ 2 * ind q + 2 * n * fCoeff n q + ff q
  have hrs : rhs = fun q => n ^ 2 * ind q + (2 * n * fCoeff n q + ff q) := by
    funext q; simp [rhs]; ring
  rw [hrs, coefficientConvolution_add_left]
  have h1 : coefficientConvolution (fun j => n * ind j)
      (fun q => n ^ 2 * ind q + (2 * n * fCoeff n q + ff q)) k =
      n ^ 3 * ind k + 2 * n ^ 2 * fCoeff n k + n * ff k := by
    rw [coefficientConvolution_add_right]
    have hni : coefficientConvolution (fun j => n * ind j) (fun q => n ^ 2 * ind q) k =
        n ^ 3 * ind k := by
      rw [coeff_mul_const_left, coeff_mul_const_right, ind_mul_ind]; ring
    have hrest :
        coefficientConvolution (fun j => n * ind j)
            (fun q => 2 * n * fCoeff n q + ff q) k =
          2 * n ^ 2 * fCoeff n k + n * ff k := by
      rw [coefficientConvolution_add_right, coeff_mul_const_left, coeff_mul_const_left]
      have ha : coefficientConvolution ind (fun q => 2 * n * fCoeff n q) k =
          2 * n * fCoeff n k := by
        rw [coeff_mul_const_right, ind_mul_left]
      rw [ha, ind_mul_left]
      ring
    rw [hni, hrest]
    ring
  have h2 : coefficientConvolution (fCoeff n)
      (fun q => n ^ 2 * ind q + (2 * n * fCoeff n q + ff q)) k =
      n ^ 2 * fCoeff n k + 2 * n * ff k + coefficientConvolution (fCoeff n) ff k := by
    rw [coefficientConvolution_add_right, coeff_mul_const_right, ind_mul_right]
    rw [coefficientConvolution_add_right, coeff_mul_const_right]
    ring
  rw [h1, h2]
  ring

/-- `(f*T)_{k+1} = (f*S)_k` where `S_j = [y^j](3n² + 3nf + f²)`. -/
private theorem coeff_conv_T_shift (n k : Nat) (hn : 1 ≤ n) :
    coefficientConvolution (fCoeff n) (T n) (k + 1) =
      coefficientConvolution (fCoeff n)
        (fun j => 3 * n ^ 2 * ind j + 3 * n * fCoeff n j +
          coefficientConvolution (fCoeff n) (fCoeff n) j) k := by
  unfold coefficientConvolution
  -- Drop the final `T_0 = 0` summand.
  have hr : List.range (k + 2) = List.range (k + 1) ++ [k + 1] := List.range_succ
  rw [hr, List.map_append, List.sum_append]
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.sub_self]
  have hlast : fCoeff n (k + 1) * T n 0 = 0 := by simp [T]
  rw [hlast, Nat.add_zero]
  refine congrArg List.sum <| List.map_congr_left fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
  have : k + 1 - i = (k - i) + 1 := by omega
  rw [this, T_succ_eq n (k - i) hn]
  simp [coefficientConvolution]

/-- `B_{k+1} = [y^k](n+f)^3`. -/
theorem B_succ_eq_nPlusF_cubed (n k : Nat) (hn : 1 ≤ n) :
    B n (k + 1) = tripleConvolution (nPlusF n) k := by
  have hB : B n (k + 1) =
      n ^ 3 * ind k + coefficientConvolution (fCoeff n) (T n) (k + 1) := by
    simp only [B, ind, coefficientConvolution]
    by_cases hk : k = 0
    · subst hk; simp
    · have : ¬ (k + 1 = 1) := by omega
      simp [this]
  rw [hB, coeff_conv_T_shift n k hn, nPlusF_cubed]
  set ff := coefficientConvolution (fCoeff n) (fCoeff n)
  set S : Nat → Nat := fun j => 3 * n ^ 2 * ind j + 3 * n * fCoeff n j + ff j
  have hS :
      coefficientConvolution (fCoeff n) S k =
        3 * n ^ 2 * fCoeff n k + 3 * n * ff k +
          coefficientConvolution (fCoeff n) ff k := by
    have hrs : S = fun j => 3 * n ^ 2 * ind j + (3 * n * fCoeff n j + ff j) := by
      funext j; simp [S]; ring
    rw [hrs, coefficientConvolution_add_right, coeff_mul_const_right, ind_mul_right]
    rw [coefficientConvolution_add_right, coeff_mul_const_right]
    ring
  have hgoal :
      n ^ 3 * ind k +
          coefficientConvolution (fCoeff n)
            (fun j => 3 * n ^ 2 * ind j + 3 * n * fCoeff n j +
              coefficientConvolution (fCoeff n) (fCoeff n) j) k =
        n ^ 3 * ind k + 3 * n ^ 2 * fCoeff n k + 3 * n * ff k +
          coefficientConvolution (fCoeff n) ff k := by
    have h := congrArg (fun t => n ^ 3 * ind k + t) hS
    -- Flatten the nested sum on the RHS of `h`.
    simpa [S, ff, Nat.add_assoc] using h
  exact hgoal

/-- Manuscript identity: `B_d = [y^{d+2}] g^3`. -/
theorem B_eq_triple_gCoeff (n d : Nat) (hn : 1 ≤ n) :
    B n d = tripleConvolution (gCoeff n) (d + 2) := by
  match d with
  | 0 =>
      simp only [B_zero]
      refine Eq.symm ?_
      unfold tripleConvolution
      have hshift :=
        coeff_conv_gCoeff_left n (coefficientConvolution (gCoeff n) (gCoeff n)) 1
      rw [show (0 + 2 : Nat) = 1 + 1 from rfl, hshift]
      unfold coefficientConvolution
      have hr : List.range 2 = [0, 1] := by decide
      simp [hr]
  | d + 1 =>
      rw [B_succ_eq_nPlusF_cubed n d hn, ← gCoeff_cubed_shift]

end DualModel

end ThetaNNNOne
