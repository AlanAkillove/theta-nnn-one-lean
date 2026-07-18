import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import ThetaNNNOne.ThetaCographic

/-!
# Cographic characterisation: cardinality half

Completes `ConnectedAfterDelete → (N n).Indep` by proving `ncard I ≤ 3`,
then assembles the full equivalence with `injOn_of_connected` and
`connected_of_N_indep`.
-/

open Set Function Matroid

namespace ThetaNNNOne

namespace DualModel

/-! ## Source-side under three path cuts -/

/-- Vertices on the source side of cuts `j0,j1,j2` on the three large paths. -/
def sourceSide {n : Nat} (hn : 1 ≤ n) (j0 j1 j2 : Fin n) : Set (Vertex n) :=
  { v | v = .source ∨
      (∃ t : Nat, ∃ ht : t ≤ n, t ≤ j0.val ∧ v = pathVertex hn 0 t ht) ∨
      (∃ t : Nat, ∃ ht : t ≤ n, t ≤ j1.val ∧ v = pathVertex hn 1 t ht) ∨
      (∃ t : Nat, ∃ ht : t ≤ n, t ≤ j2.val ∧ v = pathVertex hn 2 t ht) }

theorem source_mem_sourceSide {n : Nat} (hn : 1 ≤ n) (j0 j1 j2 : Fin n) :
    (Vertex.source : Vertex n) ∈ sourceSide hn j0 j1 j2 :=
  Or.inl rfl

theorem sink_not_mem_sourceSide {n : Nat} (hn : 1 ≤ n) (j0 j1 j2 : Fin n) :
    (Vertex.sink : Vertex n) ∉ sourceSide hn j0 j1 j2 := by
  rintro (h | ⟨t, ht, htj, hv⟩ | ⟨t, ht, htj, hv⟩ | ⟨t, ht, htj, hv⟩)
  · cases h
  · have := (pathVertex_eq_sink_iff hn 0 t ht).mp hv.symm; omega
  · have := (pathVertex_eq_sink_iff hn 1 t ht).mp hv.symm; omega
  · have := (pathVertex_eq_sink_iff hn 2 t ht).mp hv.symm; omega

private def cutVal (j0 j1 j2 : Fin n) (i : Fin 3) : Nat :=
  if i = 0 then j0.val else if i = 1 then j1.val else j2.val

private theorem cutVal_zero (j0 j1 j2 : Fin n) : cutVal j0 j1 j2 0 = j0.val := by
  simp [cutVal]

private theorem cutVal_one (j0 j1 j2 : Fin n) : cutVal j0 j1 j2 1 = j1.val := by
  simp [cutVal]

private theorem cutVal_two (j0 j1 j2 : Fin n) : cutVal j0 j1 j2 2 = j2.val := by
  simp [cutVal]

private def cutEdge (n : Nat) (j0 j1 j2 : Fin n) (i : Fin 3) : Edge n :=
  if i = 0 then pathEdge n 0 j0 else if i = 1 then pathEdge n 1 j1 else pathEdge n 2 j2

private theorem cutEdge_mem {n : Nat} {I : Set (Edge n)} {j0 j1 j2 : Fin n}
    (hj0 : pathEdge n 0 j0 ∈ I) (hj1 : pathEdge n 1 j1 ∈ I)
    (hj2 : pathEdge n 2 j2 ∈ I) (i : Fin 3) :
    cutEdge n j0 j1 j2 i ∈ I := by
  fin_cases i <;> simpa [cutEdge] using ‹_›
/-- If `pathVertex i t` lies on the source side, then `t ≤ cutVal i`. -/
theorem le_cutVal_of_mem_sourceSide {n : Nat} (hn : 1 ≤ n) {j0 j1 j2 : Fin n}
    {i : Fin 3} {t : Nat} {ht : t ≤ n}
    (hu : pathVertex hn i t ht ∈ sourceSide hn j0 j1 j2) :
    t ≤ cutVal j0 j1 j2 i := by
  fin_cases i
  · -- path 0
    rcases hu with hsrc | ⟨t', ht', htj, hv⟩ | ⟨t', ht', htj, hv⟩ | ⟨t', ht', htj, hv⟩
    · have := (pathVertex_eq_source_iff hn 0 t ht).mp hsrc; omega
    · -- same path 0
      by_cases hz : t = 0 ∨ t = n ∨ t' = 0 ∨ t' = n
      · rcases hz with h | h | h | h
        · have := (pathVertex_eq_source_iff hn 0 t ht).mpr h; omega
        · have hsn := (pathVertex_eq_sink_iff hn 0 t ht).mpr h
          have : pathVertex hn 0 t' ht' = .sink := hv.symm.trans hsn
          have := (pathVertex_eq_sink_iff hn 0 t' ht').mp this; omega
        · have hsr := (pathVertex_eq_source_iff hn 0 t' ht').mpr h
          have : pathVertex hn 0 t ht = .source := hv.trans hsr
          have := (pathVertex_eq_source_iff hn 0 t ht).mp this; omega
        · have := (pathVertex_eq_sink_iff hn 0 t' ht').mpr h; omega
      · push Not at hz
        obtain ⟨a, b, c, d⟩ := hz
        obtain ⟨_, heq⟩ := pathVertex_eq_of_interior hn a b c d hv
        simp [cutVal_zero]; omega
    · -- claimed path 1 witness for a path-0 vertex
      by_cases hz : t = 0 ∨ t = n ∨ t' = 0 ∨ t' = n
      · rcases hz with h | h | h | h
        · have := (pathVertex_eq_source_iff hn 0 t ht).mpr h; omega
        · have hsn := (pathVertex_eq_sink_iff hn 0 t ht).mpr h
          have : pathVertex hn 1 t' ht' = .sink := hv.symm.trans hsn
          have := (pathVertex_eq_sink_iff hn 1 t' ht').mp this; omega
        · have hsr := (pathVertex_eq_source_iff hn 1 t' ht').mpr h
          have : pathVertex hn 0 t ht = .source := hv.trans hsr
          have := (pathVertex_eq_source_iff hn 0 t ht).mp this; omega
        · have := (pathVertex_eq_sink_iff hn 1 t' ht').mpr h; omega
      · push Not at hz
        obtain ⟨a, b, c, d⟩ := hz
        obtain ⟨hi, _⟩ := pathVertex_eq_of_interior hn a b c d hv
        cases hi  -- 0 = 1
    · by_cases hz : t = 0 ∨ t = n ∨ t' = 0 ∨ t' = n
      · rcases hz with h | h | h | h
        · have := (pathVertex_eq_source_iff hn 0 t ht).mpr h; omega
        · have hsn := (pathVertex_eq_sink_iff hn 0 t ht).mpr h
          have : pathVertex hn 2 t' ht' = .sink := hv.symm.trans hsn
          have := (pathVertex_eq_sink_iff hn 2 t' ht').mp this; omega
        · have hsr := (pathVertex_eq_source_iff hn 2 t' ht').mpr h
          have : pathVertex hn 0 t ht = .source := hv.trans hsr
          have := (pathVertex_eq_source_iff hn 0 t ht).mp this; omega
        · have := (pathVertex_eq_sink_iff hn 2 t' ht').mpr h; omega
      · push Not at hz
        obtain ⟨a, b, c, d⟩ := hz
        obtain ⟨hi, _⟩ := pathVertex_eq_of_interior hn a b c d hv
        cases hi
  · -- path 1 (symmetric)
    rcases hu with hsrc | ⟨t', ht', htj, hv⟩ | ⟨t', ht', htj, hv⟩ | ⟨t', ht', htj, hv⟩
    · have := (pathVertex_eq_source_iff hn 1 t ht).mp hsrc; omega
    · by_cases hz : t = 0 ∨ t = n ∨ t' = 0 ∨ t' = n
      · rcases hz with h | h | h | h
        · have := (pathVertex_eq_source_iff hn 1 t ht).mpr h; omega
        · have hsn := (pathVertex_eq_sink_iff hn 1 t ht).mpr h
          have : pathVertex hn 0 t' ht' = .sink := hv.symm.trans hsn
          have := (pathVertex_eq_sink_iff hn 0 t' ht').mp this; omega
        · have hsr := (pathVertex_eq_source_iff hn 0 t' ht').mpr h
          have : pathVertex hn 1 t ht = .source := hv.trans hsr
          have := (pathVertex_eq_source_iff hn 1 t ht).mp this; omega
        · have := (pathVertex_eq_sink_iff hn 0 t' ht').mpr h; omega
      · push Not at hz
        obtain ⟨a, b, c, d⟩ := hz
        obtain ⟨hi, _⟩ := pathVertex_eq_of_interior hn a b c d hv
        cases hi
    · by_cases hz : t = 0 ∨ t = n ∨ t' = 0 ∨ t' = n
      · rcases hz with h | h | h | h
        · have := (pathVertex_eq_source_iff hn 1 t ht).mpr h; omega
        · have hsn := (pathVertex_eq_sink_iff hn 1 t ht).mpr h
          have : pathVertex hn 1 t' ht' = .sink := hv.symm.trans hsn
          have := (pathVertex_eq_sink_iff hn 1 t' ht').mp this; omega
        · have hsr := (pathVertex_eq_source_iff hn 1 t' ht').mpr h
          have : pathVertex hn 1 t ht = .source := hv.trans hsr
          have := (pathVertex_eq_source_iff hn 1 t ht).mp this; omega
        · have := (pathVertex_eq_sink_iff hn 1 t' ht').mpr h; omega
      · push Not at hz
        obtain ⟨a, b, c, d⟩ := hz
        obtain ⟨_, heq⟩ := pathVertex_eq_of_interior hn a b c d hv
        simp [cutVal_one]; omega
    · by_cases hz : t = 0 ∨ t = n ∨ t' = 0 ∨ t' = n
      · rcases hz with h | h | h | h
        · have := (pathVertex_eq_source_iff hn 1 t ht).mpr h; omega
        · have hsn := (pathVertex_eq_sink_iff hn 1 t ht).mpr h
          have : pathVertex hn 2 t' ht' = .sink := hv.symm.trans hsn
          have := (pathVertex_eq_sink_iff hn 2 t' ht').mp this; omega
        · have hsr := (pathVertex_eq_source_iff hn 2 t' ht').mpr h
          have : pathVertex hn 1 t ht = .source := hv.trans hsr
          have := (pathVertex_eq_source_iff hn 1 t ht).mp this; omega
        · have := (pathVertex_eq_sink_iff hn 2 t' ht').mpr h; omega
      · push Not at hz
        obtain ⟨a, b, c, d⟩ := hz
        obtain ⟨hi, _⟩ := pathVertex_eq_of_interior hn a b c d hv
        cases hi
  · -- path 2
    rcases hu with hsrc | ⟨t', ht', htj, hv⟩ | ⟨t', ht', htj, hv⟩ | ⟨t', ht', htj, hv⟩
    · have := (pathVertex_eq_source_iff hn 2 t ht).mp hsrc; omega
    · by_cases hz : t = 0 ∨ t = n ∨ t' = 0 ∨ t' = n
      · rcases hz with h | h | h | h
        · have := (pathVertex_eq_source_iff hn 2 t ht).mpr h; omega
        · have hsn := (pathVertex_eq_sink_iff hn 2 t ht).mpr h
          have : pathVertex hn 0 t' ht' = .sink := hv.symm.trans hsn
          have := (pathVertex_eq_sink_iff hn 0 t' ht').mp this; omega
        · have hsr := (pathVertex_eq_source_iff hn 0 t' ht').mpr h
          have : pathVertex hn 2 t ht = .source := hv.trans hsr
          have := (pathVertex_eq_source_iff hn 2 t ht).mp this; omega
        · have := (pathVertex_eq_sink_iff hn 0 t' ht').mpr h; omega
      · push Not at hz
        obtain ⟨a, b, c, d⟩ := hz
        obtain ⟨hi, _⟩ := pathVertex_eq_of_interior hn a b c d hv
        cases hi
    · by_cases hz : t = 0 ∨ t = n ∨ t' = 0 ∨ t' = n
      · rcases hz with h | h | h | h
        · have := (pathVertex_eq_source_iff hn 2 t ht).mpr h; omega
        · have hsn := (pathVertex_eq_sink_iff hn 2 t ht).mpr h
          have : pathVertex hn 1 t' ht' = .sink := hv.symm.trans hsn
          have := (pathVertex_eq_sink_iff hn 1 t' ht').mp this; omega
        · have hsr := (pathVertex_eq_source_iff hn 1 t' ht').mpr h
          have : pathVertex hn 2 t ht = .source := hv.trans hsr
          have := (pathVertex_eq_source_iff hn 2 t ht).mp this; omega
        · have := (pathVertex_eq_sink_iff hn 1 t' ht').mpr h; omega
      · push Not at hz
        obtain ⟨a, b, c, d⟩ := hz
        obtain ⟨hi, _⟩ := pathVertex_eq_of_interior hn a b c d hv
        cases hi
    · by_cases hz : t = 0 ∨ t = n ∨ t' = 0 ∨ t' = n
      · rcases hz with h | h | h | h
        · have := (pathVertex_eq_source_iff hn 2 t ht).mpr h; omega
        · have hsn := (pathVertex_eq_sink_iff hn 2 t ht).mpr h
          have : pathVertex hn 2 t' ht' = .sink := hv.symm.trans hsn
          have := (pathVertex_eq_sink_iff hn 2 t' ht').mp this; omega
        · have hsr := (pathVertex_eq_source_iff hn 2 t' ht').mpr h
          have : pathVertex hn 2 t ht = .source := hv.trans hsr
          have := (pathVertex_eq_source_iff hn 2 t ht).mp this; omega
        · have := (pathVertex_eq_sink_iff hn 2 t' ht').mpr h; omega
      · push Not at hz
        obtain ⟨a, b, c, d⟩ := hz
        obtain ⟨_, heq⟩ := pathVertex_eq_of_interior hn a b c d hv
        simp [cutVal_two]; omega

private theorem mem_sourceSide_of_le {n : Nat} (hn : 1 ≤ n) {j0 j1 j2 : Fin n}
    {i : Fin 3} {t : Nat} {ht : t ≤ n} (hle : t ≤ cutVal j0 j1 j2 i) :
    pathVertex hn i t ht ∈ sourceSide hn j0 j1 j2 := by
  refine Or.inr ?_
  fin_cases i
  · exact Or.inl ⟨t, ht, by simpa [cutVal_zero] using hle, rfl⟩
  · exact Or.inr (Or.inl ⟨t, ht, by simpa [cutVal_one] using hle, rfl⟩)
  · exact Or.inr (Or.inr ⟨t, ht, by simpa [cutVal_two] using hle, rfl⟩)

private theorem step_stays_sourceSide {n : Nat} (hn : 1 ≤ n) {I : Set (Edge n)}
    {j0 j1 j2 : Fin n}
    (hj0 : pathEdge n 0 j0 ∈ I) (hj1 : pathEdge n 1 j1 ∈ I)
    (hj2 : pathEdge n 2 j2 ∈ I) (htip : tip n ∈ I)
    {u v : Vertex n} {e : Edge n}
    (he : e ∉ I) (hinc : Inc hn e u v)
    (hu : u ∈ sourceSide hn j0 j1 j2) :
    v ∈ sourceSide hn j0 j1 j2 := by
  cases e with
  | inr _ => exact (he htip).elim
  | inl p =>
      obtain ⟨i, j⟩ := p
      have hdel := cutEdge_mem hj0 hj1 hj2 i
      rcases hinc with h | h
      · have : (u, v) =
            (pathVertex hn i j.val (Nat.le_of_lt j.isLt),
              pathVertex hn i (j.val + 1) (by omega)) := by
          simpa [endpoints] using h.symm
        obtain ⟨rfl, rfl⟩ := this
        have hjle := le_cutVal_of_mem_sourceSide hn hu
        by_cases hlt : j.val < cutVal j0 j1 j2 i
        · exact mem_sourceSide_of_le hn (Nat.succ_le_of_lt hlt)
        · have hjEq : j.val = cutVal j0 j1 j2 i := by omega
          have heq : Sum.inl (i, j) = cutEdge n j0 j1 j2 i := by
            fin_cases i
            · have : j = j0 := Fin.ext (by simpa [cutVal] using hjEq)
              simp [cutEdge, pathEdge, this]
            · have : j = j1 := Fin.ext (by simpa [cutVal] using hjEq)
              simp [cutEdge, pathEdge, this]
            · have : j = j2 := Fin.ext (by simpa [cutVal] using hjEq)
              simp [cutEdge, pathEdge, this]
          exact (he (heq ▸ hdel)).elim
      · have : (v, u) =
            (pathVertex hn i j.val (Nat.le_of_lt j.isLt),
              pathVertex hn i (j.val + 1) (by omega)) := by
          simpa [endpoints] using h.symm
        obtain ⟨rfl, rfl⟩ := this
        have hj1le := le_cutVal_of_mem_sourceSide hn hu
        exact mem_sourceSide_of_le hn (Nat.le_of_succ_le hj1le)

theorem walk_stays_sourceSide {n : Nat} (hn : 1 ≤ n) {I : Set (Edge n)}
    {j0 j1 j2 : Fin n}
    (hj0 : pathEdge n 0 j0 ∈ I) (hj1 : pathEdge n 1 j1 ∈ I)
    (hj2 : pathEdge n 2 j2 ∈ I) (htip : tip n ∈ I)
    {u w : Vertex n} (hw : Walk hn I u w)
    (hu : u ∈ sourceSide hn j0 j1 j2) :
    w ∈ sourceSide hn j0 j1 j2 := by
  induction hw with
  | refl => exact hu
  | step he hinc _ ih =>
      exact ih (step_stays_sourceSide hn hj0 hj1 hj2 htip he hinc hu)

theorem not_walk_source_sink_of_four_cuts {n : Nat} (hn : 1 ≤ n) {I : Set (Edge n)}
    {j0 j1 j2 : Fin n}
    (hj0 : pathEdge n 0 j0 ∈ I) (hj1 : pathEdge n 1 j1 ∈ I)
    (hj2 : pathEdge n 2 j2 ∈ I) (htip : tip n ∈ I) :
    ¬ Walk hn I .source .sink := fun hw =>
  sink_not_mem_sourceSide hn j0 j1 j2
    (walk_stays_sourceSide hn hj0 hj1 hj2 htip hw (source_mem_sourceSide hn j0 j1 j2))

/-! ## `ncard ≤ 3` and the full equivalence -/

theorem ncard_le_three_of_connected {n : Nat} (hn : 1 ≤ n) {I : Set (Edge n)}
    (hinj : InjOn (classLabel n) I) (hconn : ConnectedAfterDelete hn I) :
    I.ncard ≤ 3 := by
  classical
  by_contra hgt
  push Not at hgt
  by_cases hmiss : ∃ ℓ : Fin 4, ∀ e ∈ I, classLabel n e ≠ ℓ
  · obtain ⟨ℓ, hℓ⟩ := hmiss
    have himg : (classLabel n '' I).ncard ≤ 3 := by
      have hsub : classLabel n '' I ⊆ (univ : Set (Fin 4)) \ {ℓ} := by
        intro x hx
        refine ⟨mem_univ x, ?_⟩
        rintro rfl
        obtain ⟨e, heI, rfl⟩ := hx
        exact (hℓ e heI rfl).elim
      calc
        (classLabel n '' I).ncard
            ≤ ((univ : Set (Fin 4)) \ {ℓ}).ncard :=
              ncard_le_ncard hsub (Set.toFinite _)
        _ = 3 := by simp [ncard_sdiff_singleton_of_mem (mem_univ ℓ), ncard_univ]
    have : I.ncard ≤ 3 := by rwa [hinj.ncard_image] at himg
    omega
  · push Not at hmiss
    obtain ⟨e0, he0, lab0⟩ := hmiss 0
    obtain ⟨e1, he1, lab1⟩ := hmiss 1
    obtain ⟨e2, he2, lab2⟩ := hmiss 2
    obtain ⟨e3, he3, lab3⟩ := hmiss 3
    have tipI : tip n ∈ I := by
      match e3 with
      | Sum.inr _ => simpa [tip] using he3
      | Sum.inl (i, _) =>
          have : i.val = 3 := by
            have h := congrArg Fin.val lab3
            simpa [classLabel, classOfLarge] using h
          omega
    obtain ⟨j0, hj0⟩ : ∃ j, pathEdge n 0 j ∈ I := by
      match e0 with
      | Sum.inl (i, j) =>
          have : i = 0 := Fin.ext <| by
            have h := congrArg Fin.val lab0
            simpa [classLabel, classOfLarge] using h
          subst this; exact ⟨j, he0⟩
      | Sum.inr _ =>
          have : (3 : Nat) = 0 := by
            have h := congrArg Fin.val lab0
            simpa [classLabel] using h
          omega
    obtain ⟨j1, hj1⟩ : ∃ j, pathEdge n 1 j ∈ I := by
      match e1 with
      | Sum.inl (i, j) =>
          have : i = 1 := Fin.ext <| by
            have h := congrArg Fin.val lab1
            simpa [classLabel, classOfLarge] using h
          subst this; exact ⟨j, he1⟩
      | Sum.inr _ =>
          have : (3 : Nat) = 1 := by
            have h := congrArg Fin.val lab1
            simpa [classLabel] using h
          omega
    obtain ⟨j2, hj2⟩ : ∃ j, pathEdge n 2 j ∈ I := by
      match e2 with
      | Sum.inl (i, j) =>
          have : i = 2 := Fin.ext <| by
            have h := congrArg Fin.val lab2
            simpa [classLabel, classOfLarge] using h
          subst this; exact ⟨j, he2⟩
      | Sum.inr _ =>
          have : (3 : Nat) = 2 := by
            have h := congrArg Fin.val lab2
            simpa [classLabel] using h
          omega
    exact not_walk_source_sink_of_four_cuts hn hj0 hj1 hj2 tipI (hconn _ _)

theorem N_indep_of_connected {n : Nat} (hn : 1 ≤ n) {I : Set (Edge n)}
    (hconn : ConnectedAfterDelete hn I) : (N n).Indep I := by
  have hinj := injOn_of_connected hn hconn
  exact N_indep_iff'.2 ⟨ncard_le_three_of_connected hn hinj hconn, hinj⟩

/-- Cographic characterisation of `N n` on the explicit theta model. -/
theorem connectedAfterDelete_iff_N_indep {n : Nat} (hn : 1 ≤ n) {I : Set (Edge n)} :
    ConnectedAfterDelete hn I ↔ (N n).Indep I :=
  ⟨N_indep_of_connected hn, connected_of_N_indep hn⟩

/--
Manuscript exact log-concavity classification for the cycle matroid of
`Θ(n,n,n,1)` on the shared ground set (`graphicTheta = N.dual`):
Whitney numbers of the second kind (`whitneyNDual`, equal to
`whitneySecond (graphicTheta n)`) are log-concave at every positive index
if and only if `n ≤ 25`.

The identification `graphicTheta = N.dual` is justified by the cographic
characterisation `connectedAfterDelete_iff_N_indep` above (together with the
standard fact that, for a connected graph, cographic independence is
connectivity after deletion).
-/
theorem graphicTheta_logConcavity_classification (n : Nat) (hn : 1 ≤ n) :
    (∀ i, 1 ≤ i → i + 1 ≤ rankM n →
        whitneyNDual n i * whitneyNDual n i ≥
          whitneyNDual n (i - 1) * whitneyNDual n (i + 1)) ↔
      n ≤ 25 :=
  whitneyNDual_logConcavity_classification n hn

/-- Unique Whitney failure for `graphicTheta` when `n ≥ 26`: at rank `i = 3n - 4`. -/
theorem graphicTheta_unique_failure {n : Nat} (hn : 26 ≤ n) :
    let i := whitneyOf n 2
    ¬ (whitneyNDual n i * whitneyNDual n i ≥
          whitneyNDual n (i - 1) * whitneyNDual n (i + 1)) ∧
      (∀ j, 1 ≤ j → j + 1 ≤ rankM n → defectOf n j ≠ 2 →
        whitneyNDual n j * whitneyNDual n j ≥
          whitneyNDual n (j - 1) * whitneyNDual n (j + 1)) :=
  whitneyNDual_unique_failure hn

end DualModel

end ThetaNNNOne
