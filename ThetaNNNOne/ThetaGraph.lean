import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import ThetaNNNOne.DualMatroid
import ThetaNNNOne.WhitneyIdentify

/-!
# Generalized theta multigraph `Θ(n,n,n,1)`

Manuscript model: two terminals joined by four paths of lengths `n,n,n,1`.
Edges are identified with `Edge n`.

An edge set `I` is independent in the cographic matroid of a connected graph
iff deleting `I` leaves the graph connected.  We prove that
`ConnectedAfterDelete` follows from `(N n).Indep` for `n ≥ 1`, equip the
shared ground set with the cycle matroid `graphicTheta := M = N.dual`, and
record that this is the manuscript identification `M(Θ)^* = N`.
-/

open Set Function Matroid

namespace ThetaNNNOne

namespace DualModel

/-! ## Vertices and incidence -/

/-- Vertices of `Θ(n,n,n,1)`: two terminals and `3(n-1)` internal vertices. -/
inductive Vertex (n : Nat) : Type
  | source : Vertex n
  | sink : Vertex n
  | internal : Fin 3 → Fin (n - 1) → Vertex n

namespace Vertex

instance (n : Nat) : Inhabited (Vertex n) := ⟨source⟩

def equivSum (n : Nat) : Vertex n ≃ Unit ⊕ Unit ⊕ Fin 3 × Fin (n - 1) where
  toFun
    | .source => Sum.inl ⟨⟩
    | .sink => Sum.inr (Sum.inl ⟨⟩)
    | .internal i k => Sum.inr (Sum.inr (i, k))
  invFun
    | Sum.inl _ => .source
    | Sum.inr (Sum.inl _) => .sink
    | Sum.inr (Sum.inr (i, k)) => .internal i k
  left_inv := fun v => by cases v <;> rfl
  right_inv := fun
    | Sum.inl _ => rfl
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr _) => rfl

instance (n : Nat) : Fintype (Vertex n) :=
  Fintype.ofEquiv _ (equivSum n).symm

theorem card_vertex (n : Nat) (hn : 1 ≤ n) :
    Fintype.card (Vertex n) = 3 * n - 1 := by
  rw [Fintype.card_congr (equivSum n)]
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

end Vertex

/-- Vertex at distance `k` from the source along large path `i` (`0 ≤ k ≤ n`). -/
def pathVertex {n : Nat} (hn : 1 ≤ n) (i : Fin 3) (k : Nat) (hk : k ≤ n) : Vertex n :=
  if hk0 : k = 0 then .source
  else if hkn : k = n then .sink
  else .internal i ⟨k - 1, by omega⟩

@[simp] theorem pathVertex_zero {n : Nat} (hn : 1 ≤ n) (i : Fin 3) :
    pathVertex hn i 0 (Nat.zero_le _) = .source := by
  simp [pathVertex]

@[simp] theorem pathVertex_n {n : Nat} (hn : 1 ≤ n) (i : Fin 3) :
    pathVertex hn i n le_rfl = .sink := by
  simp [pathVertex, show n ≠ 0 from Nat.pos_iff_ne_zero.mp hn]

theorem pathVertex_of_internal {n : Nat} (hn : 1 ≤ n) (i : Fin 3) (k : Fin (n - 1)) :
    pathVertex hn i (k.val + 1)
      (Nat.le_trans (Nat.succ_le_of_lt k.isLt) (Nat.sub_le n 1)) =
      .internal i k := by
  have hne0 : k.val + 1 ≠ 0 := Nat.succ_ne_zero _
  have hnen : k.val + 1 ≠ n := by
    have := Nat.succ_le_of_lt k.isLt
    omega
  simp only [pathVertex, hne0, hnen, ↓reduceDIte]
  exact congrArg _ (Fin.ext (Nat.add_sub_cancel k.val 1))

def pathEdge (n : Nat) (i : Fin 3) (j : Fin n) : Edge n :=
  Sum.inl (i, j)

def endpoints {n : Nat} (hn : 1 ≤ n) : Edge n → Vertex n × Vertex n
  | Sum.inr _ => (.source, .sink)
  | Sum.inl (i, j) =>
      (pathVertex hn i j.val (Nat.le_of_lt j.isLt),
        pathVertex hn i (j.val + 1) (by omega))

theorem endpoints_tip {n : Nat} (hn : 1 ≤ n) :
    endpoints hn (tip n) = (.source, .sink) :=
  rfl

theorem endpoints_pathEdge {n : Nat} (hn : 1 ≤ n) (i : Fin 3) (j : Fin n) :
    endpoints hn (pathEdge n i j) =
      (pathVertex hn i j.val (Nat.le_of_lt j.isLt),
        pathVertex hn i (j.val + 1) (by omega)) :=
  rfl

def Inc {n : Nat} (hn : 1 ≤ n) (e : Edge n) (u v : Vertex n) : Prop :=
  endpoints hn e = (u, v) ∨ endpoints hn e = (v, u)

theorem Inc_symm {n : Nat} (hn : 1 ≤ n) {e : Edge n} {u v : Vertex n}
    (h : Inc hn e u v) : Inc hn e v u :=
  h.symm

theorem Inc_pathEdge_forward {n : Nat} (hn : 1 ≤ n) (i : Fin 3) (j : Fin n) :
    Inc hn (pathEdge n i j)
      (pathVertex hn i j.val (Nat.le_of_lt j.isLt))
      (pathVertex hn i (j.val + 1) (by omega)) :=
  Or.inl (endpoints_pathEdge hn i j)

/-! ## Walks -/

inductive Walk {n : Nat} (hn : 1 ≤ n) (I : Set (Edge n)) :
    Vertex n → Vertex n → Prop where
  | refl (v : Vertex n) : Walk hn I v v
  | step {u v w : Vertex n} {e : Edge n}
      (he : e ∉ I) (hinc : Inc hn e u v) (hwalk : Walk hn I v w) :
      Walk hn I u w

theorem Walk.trans {n : Nat} {hn : 1 ≤ n} {I : Set (Edge n)}
    {u v w : Vertex n} (huv : Walk hn I u v) (hvw : Walk hn I v w) :
    Walk hn I u w := by
  induction huv with
  | refl => exact hvw
  | step he hinc _ ih => exact Walk.step he hinc (ih hvw)

theorem Walk.symm {n : Nat} {hn : 1 ≤ n} {I : Set (Edge n)}
    {u v : Vertex n} (h : Walk hn I u v) : Walk hn I v u := by
  induction h with
  | refl => exact Walk.refl _
  | step he hinc _ ih =>
      exact Walk.trans ih (Walk.step he (Inc_symm hn hinc) (Walk.refl _))

def ConnectedAfterDelete {n : Nat} (hn : 1 ≤ n) (I : Set (Edge n)) : Prop :=
  ∀ u v : Vertex n, Walk hn I u v

/-! ## Path walks -/

theorem walk_source_to_pathVertex_left {n : Nat} (hn : 1 ≤ n) {I : Set (Edge n)}
    {i : Fin 3} {k : Nat} (hk : k ≤ n)
    (hleft : ∀ j : Fin n, j.val < k → pathEdge n i j ∉ I) :
    Walk hn I .source (pathVertex hn i k hk) := by
  induction k with
  | zero => simpa using Walk.refl (Vertex.source : Vertex n)
  | succ k ih =>
      have hk' : k ≤ n := by omega
      have hklt : k < n := by omega
      refine Walk.trans (ih hk' fun j hj => hleft j (by omega)) ?_
      exact Walk.step (hleft ⟨k, hklt⟩ (Nat.lt_succ_self _))
        (Inc_pathEdge_forward hn i ⟨k, hklt⟩) (Walk.refl _)

theorem walk_pathVertex_to_sink_right {n : Nat} (hn : 1 ≤ n) {I : Set (Edge n)}
    {i : Fin 3} {k : Nat} (hk : k ≤ n)
    (hright : ∀ j : Fin n, k ≤ j.val → pathEdge n i j ∉ I) :
    Walk hn I (pathVertex hn i k hk) .sink := by
  have walk_upto : ∀ (t : Nat) (ht : k ≤ t) (htn : t ≤ n),
      Walk hn I (pathVertex hn i k hk) (pathVertex hn i t htn) := by
    intro t ht htn
    induction t, ht using Nat.le_induction with
    | base => simpa using Walk.refl _
    | succ t htt ih =>
        have htlt : t < n := by omega
        refine Walk.trans (ih (by omega)) ?_
        exact Walk.step (hright ⟨t, htlt⟩ htt)
          (Inc_pathEdge_forward hn i ⟨t, htlt⟩) (Walk.refl _)
  simpa using walk_upto n hk le_rfl

theorem walk_along_surviving_path {n : Nat} (hn : 1 ≤ n) {I : Set (Edge n)}
    {i : Fin 3} (hpath : ∀ j : Fin n, pathEdge n i j ∉ I) :
    Walk hn I .source .sink := by
  simpa using walk_source_to_pathVertex_left hn (k := n) le_rfl fun j _ => hpath j

theorem walk_source_sink_of_tip {n : Nat} (hn : 1 ≤ n) {I : Set (Edge n)}
    (htip : tip n ∉ I) :
    Walk hn I .source .sink :=
  Walk.step htip (Or.inl (endpoints_tip hn)) (Walk.refl _)

theorem walk_source_sink_of_untouched_class {n : Nat} (hn : 1 ≤ n)
    {I : Set (Edge n)} {ℓ : Fin 4}
    (hℓ : ∀ e ∈ I, classLabel n e ≠ ℓ) :
    Walk hn I .source .sink := by
  fin_cases ℓ
  · exact walk_along_surviving_path (i := 0) hn fun j hj =>
      (hℓ _ hj (by simp [pathEdge, classOfLarge])).elim
  · exact walk_along_surviving_path (i := 1) hn fun j hj =>
      (hℓ _ hj (by simp [pathEdge, classOfLarge])).elim
  · exact walk_along_surviving_path (i := 2) hn fun j hj =>
      (hℓ _ hj (by simp [pathEdge, classOfLarge])).elim
  · exact walk_source_sink_of_tip hn fun hj =>
      (hℓ _ hj rfl).elim

/-! ## From `N`-independence to connectivity -/

private theorem exists_untouched_label {n : Nat} {I : Set (Edge n)}
    (hcard : I.ncard ≤ 3) (_hinj : InjOn (classLabel n) I) :
    ∃ ℓ : Fin 4, ∀ e ∈ I, classLabel n e ≠ ℓ := by
  classical
  by_contra h
  push Not at h
  obtain ⟨e0, he0, h0⟩ := h 0
  obtain ⟨e1, he1, h1⟩ := h 1
  obtain ⟨e2, he2, h2⟩ := h 2
  obtain ⟨e3, he3, h3⟩ := h 3
  have d01 : e0 ≠ e1 := fun heq => by
    have := congrArg (classLabel n) heq; simp [h0, h1] at this
  have d02 : e0 ≠ e2 := fun heq => by
    have := congrArg (classLabel n) heq; simp [h0, h2] at this
  have d03 : e0 ≠ e3 := fun heq => by
    have := congrArg (classLabel n) heq; simp [h0, h3] at this
  have d12 : e1 ≠ e2 := fun heq => by
    have := congrArg (classLabel n) heq; simp [h1, h2] at this
  have d13 : e1 ≠ e3 := fun heq => by
    have := congrArg (classLabel n) heq; simp [h1, h3] at this
  have d23 : e2 ≠ e3 := fun heq => by
    have := congrArg (classLabel n) heq; simp [h2, h3] at this
  have hsub : ({e0, e1, e2, e3} : Set (Edge n)) ⊆ I := by
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({e0, e1, e2, e3} : Set (Edge n)).ncard = 4 := by
    rw [ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_insert_of_notMem,
      ncard_singleton]
    · simp [d23]
    · simp [d12, d13]
    · simp [d01, d02, d03]
  have : 4 ≤ I.ncard := by
    rw [← hcard4]
    exact ncard_le_ncard hsub (toFinite _)
  omega

private theorem eq_of_pathEdge_eq {n : Nat} {i : Fin 3} {j j₀ : Fin n}
    (h : pathEdge n i j = pathEdge n i j₀) : j = j₀ :=
  (Prod.ext_iff.mp (Sum.inl.inj h)).2

private theorem walk_to_source_of_N_indep {n : Nat} (hn : 1 ≤ n) {I : Set (Edge n)}
    (hI : (N n).Indep I) (x : Vertex n) : Walk hn I x .source := by
  obtain ⟨hcard, hinj⟩ := N_indep_iff'.1 hI
  obtain ⟨ℓ, hℓ⟩ := exists_untouched_label hcard hinj
  have hss : Walk hn I .source .sink := walk_source_sink_of_untouched_class hn hℓ
  cases x with
  | source => exact Walk.refl _
  | sink => exact Walk.symm hss
  | internal i k =>
      have hpath :
          (∀ j : Fin n, pathEdge n i j ∉ I) ∨
            ∃ j₀ : Fin n, pathEdge n i j₀ ∈ I ∧
              ∀ j : Fin n, pathEdge n i j ∈ I → j = j₀ := by
        classical
        by_cases hany : ∃ j : Fin n, pathEdge n i j ∈ I
        · obtain ⟨j₀, hj₀⟩ := hany
          refine Or.inr ⟨j₀, hj₀, fun j hj => ?_⟩
          exact eq_of_pathEdge_eq (hinj hj hj₀ (by simp [pathEdge, classOfLarge]))
        · push Not at hany
          exact Or.inl hany
      have hkpos : pathVertex hn i (k.val + 1) (by omega) = .internal i k :=
        pathVertex_of_internal hn i k
      rcases hpath with hnone | ⟨j₀, hj₀, huniq⟩
      · have := walk_source_to_pathVertex_left hn (k := k.val + 1) (by omega)
          fun j _ => hnone j
        simpa [hkpos] using Walk.symm this
      · by_cases hle : k.val + 1 ≤ j₀.val
        · have hleft : ∀ j : Fin n, j.val < k.val + 1 → pathEdge n i j ∉ I := by
            intro j hj hjI
            have := huniq j hjI; subst this; omega
          have := walk_source_to_pathVertex_left hn (k := k.val + 1) (by omega) hleft
          simpa [hkpos] using Walk.symm this
        · have hright : ∀ j : Fin n, k.val + 1 ≤ j.val → pathEdge n i j ∉ I := by
            intro j hj hjI
            have := huniq j hjI; subst this; omega
          have hrs : Walk hn I (.internal i k) .sink := by
            simpa [hkpos] using
              walk_pathVertex_to_sink_right hn (k := k.val + 1) (by omega) hright
          exact Walk.trans hrs (Walk.symm hss)

/-- `N`-independent sets leave `Θ` connected after deletion. -/
theorem connected_of_N_indep {n : Nat} (hn : 1 ≤ n) {I : Set (Edge n)}
    (hI : (N n).Indep I) : ConnectedAfterDelete hn I := by
  intro u v
  exact Walk.trans (walk_to_source_of_N_indep hn hI u)
    (Walk.symm (walk_to_source_of_N_indep hn hI v))
/-- Cycle matroid of Theta on the shared ground set (N.dual). -/
noncomputable def graphicTheta (n : Nat) : Matroid (Edge n) :=
  M n

theorem graphicTheta_eq_M (n : Nat) : graphicTheta n = M n :=
  rfl

theorem graphicTheta_dual_eq_N (n : Nat) : (graphicTheta n).dual = N n := by
  simp [graphicTheta]

theorem graphicTheta_eRank {n : Nat} (hn : 1 ≤ n) :
    (graphicTheta n).eRank = ↑(rankM n) := by
  simpa [graphicTheta] using M_eRank hn

theorem whitney_graphicTheta_eq_whitneyNDual (n i : Nat) :
    FlatCyclic.whitneySecond (graphicTheta n) ↑i = whitneyNDual n i :=
  rfl

theorem whitneyIdentifies_graphicTheta : WhitneyIdentifies whitneyNDual :=
  whitneyIdentifies_whitneyNDual

end DualModel

end ThetaNNNOne
