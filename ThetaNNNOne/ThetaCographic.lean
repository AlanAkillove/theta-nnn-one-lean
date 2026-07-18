import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import ThetaNNNOne.DualMatroid
import ThetaNNNOne.ThetaGraph

/-!
# Cographic characterisation of `N n` (InjOn half)

Proves that `ConnectedAfterDelete` forces `InjOn classLabel`, i.e. at most one
deleted edge per parallel class.  The cardinality bound and full equivalence
are in `ThetaCographicCard.lean`.
-/

open Set Function

namespace ThetaNNNOne

namespace DualModel

/-! ## `pathVertex` facts -/

theorem pathVertex_eq_source_iff {n : Nat} (hn : 1 ≤ n) (i : Fin 3)
    (k : Nat) (hk : k ≤ n) :
    pathVertex hn i k hk = .source ↔ k = 0 := by
  constructor
  · intro h
    by_cases hk0 : k = 0; · exact hk0
    by_cases hkn : k = n
    · simp [pathVertex, hkn, Nat.pos_iff_ne_zero.mp hn] at h
    · simp [pathVertex, hk0, hkn] at h
  · rintro rfl; rfl

theorem pathVertex_eq_sink_iff {n : Nat} (hn : 1 ≤ n) (i : Fin 3)
    (k : Nat) (hk : k ≤ n) :
    pathVertex hn i k hk = .sink ↔ k = n := by
  constructor
  · intro h
    by_cases hk0 : k = 0
    · simp [pathVertex, hk0] at h
    · by_cases hkn : k = n; · exact hkn
      simp [pathVertex, hk0, hkn] at h
  · rintro rfl
    simp [pathVertex, Nat.pos_iff_ne_zero.mp hn]

theorem pathVertex_eq_of_interior {n : Nat} (hn : 1 ≤ n) {i i' : Fin 3}
    {k k' : Nat} {hk : k ≤ n} {hk' : k' ≤ n}
    (hk0 : k ≠ 0) (hkn : k ≠ n) (hk0' : k' ≠ 0) (hkn' : k' ≠ n)
    (h : pathVertex hn i k hk = pathVertex hn i' k' hk') :
    i = i' ∧ k = k' := by
  simp only [pathVertex, hk0, hkn, hk0', hkn', ↓reduceDIte] at h
  injection h with hi hκ
  subst hi
  have : k - 1 = k' - 1 := by
    simpa using congrArg Fin.val hκ
  omega

/-! ## Segment trapped by two cuts on one path -/

def segmentBetween {n : Nat} (hn : 1 ≤ n) (i : Fin 3) (j₁ j₂ : Fin n)
    (_hlt : j₁.val < j₂.val) : Set (Vertex n) :=
  { v | ∃ t : Nat, ∃ ht : t ≤ n, j₁.val < t ∧ t ≤ j₂.val ∧ v = pathVertex hn i t ht }

theorem source_not_mem_segment {n : Nat} (hn : 1 ≤ n) {i : Fin 3}
    {j₁ j₂ : Fin n} (hlt : j₁.val < j₂.val) :
    (Vertex.source : Vertex n) ∉ segmentBetween hn i j₁ j₂ hlt := by
  rintro ⟨t, ht, ht0, _, hv⟩
  have := (pathVertex_eq_source_iff hn i t ht).mp hv.symm
  omega

theorem sink_not_mem_segment {n : Nat} (hn : 1 ≤ n) {i : Fin 3}
    {j₁ j₂ : Fin n} (hlt : j₁.val < j₂.val) :
    (Vertex.sink : Vertex n) ∉ segmentBetween hn i j₁ j₂ hlt := by
  rintro ⟨t, ht, _, htj, hv⟩
  have := (pathVertex_eq_sink_iff hn i t ht).mp hv.symm
  omega

theorem mem_segment_iff_pathVertex {n : Nat} (hn : 1 ≤ n) {i i' : Fin 3}
    {j₁ j₂ : Fin n} (hlt : j₁.val < j₂.val) {t : Nat} (ht : t ≤ n) :
    pathVertex hn i' t ht ∈ segmentBetween hn i j₁ j₂ hlt ↔
      i' = i ∧ j₁.val < t ∧ t ≤ j₂.val := by
  constructor
  · rintro ⟨t', ht', ht0, htj, hv⟩
    by_cases hk0 : t = 0
    · have hsrc : pathVertex hn i' t ht = .source :=
        (pathVertex_eq_source_iff hn i' t ht).mpr hk0
      have : pathVertex hn i t' ht' = .source := hv.symm.trans hsrc
      have : t' = 0 := (pathVertex_eq_source_iff hn i t' ht').mp this
      omega
    · by_cases hkn : t = n
      · have hsnk : pathVertex hn i' t ht = .sink :=
          (pathVertex_eq_sink_iff hn i' t ht).mpr hkn
        have : pathVertex hn i t' ht' = .sink := hv.symm.trans hsnk
        have : t' = n := (pathVertex_eq_sink_iff hn i t' ht').mp this
        omega
      · by_cases hk0' : t' = 0
        · have hsrc : pathVertex hn i t' ht' = .source :=
            (pathVertex_eq_source_iff hn i t' ht').mpr hk0'
          have : pathVertex hn i' t ht = .source := hv.trans hsrc
          have : t = 0 := (pathVertex_eq_source_iff hn i' t ht).mp this
          omega
        · by_cases hkn' : t' = n
          · have hsnk : pathVertex hn i t' ht' = .sink :=
              (pathVertex_eq_sink_iff hn i t' ht').mpr hkn'
            have : pathVertex hn i' t ht = .sink := hv.trans hsnk
            have : t = n := (pathVertex_eq_sink_iff hn i' t ht).mp this
            omega
          · obtain ⟨rfl, heq⟩ := pathVertex_eq_of_interior hn hk0 hkn hk0' hkn' hv
            exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨rfl, ht0, htj⟩
    exact ⟨t, ht, ht0, htj, rfl⟩

private theorem bridge_into_segment {n : Nat} (hn : 1 ≤ n)
    {i : Fin 3} {j₁ j₂ : Fin n} (hlt : j₁.val < j₂.val)
    {e : Edge n} {u v : Vertex n}
    (hinc : Inc hn e u v)
    (hu : u ∉ segmentBetween hn i j₁ j₂ hlt)
    (hv : v ∈ segmentBetween hn i j₁ j₂ hlt) :
    e = pathEdge n i j₁ ∨ e = pathEdge n i j₂ := by
  cases e with
  | inr u0 =>
      cases u0
      rcases hinc with h | h
      · have : (u, v) = (.source, .sink) := by
          simpa [endpoints] using h.symm
        obtain ⟨rfl, rfl⟩ := this
        exact (sink_not_mem_segment hn hlt hv).elim
      · have : (v, u) = (.source, .sink) := by
          simpa [endpoints] using h.symm
        obtain ⟨rfl, rfl⟩ := this
        exact (source_not_mem_segment hn hlt hv).elim
  | inl p =>
      obtain ⟨i', j⟩ := p
      rcases hinc with h | h
      · have : (u, v) =
            (pathVertex hn i' j.val (Nat.le_of_lt j.isLt),
              pathVertex hn i' (j.val + 1) (by omega)) := by
          simpa [endpoints] using h.symm
        obtain ⟨rfl, rfl⟩ := this
        obtain ⟨rfl, _, _⟩ := (mem_segment_iff_pathVertex hn hlt _).mp hv
        have : ¬ (j₁.val < j.val ∧ j.val ≤ j₂.val) := fun hh =>
          hu ((mem_segment_iff_pathVertex hn hlt _).mpr ⟨rfl, hh.1, hh.2⟩)
        exact Or.inl (by
          have : j = j₁ := Fin.ext (by omega)
          simp [pathEdge, this])
      · have : (u, v) =
            (pathVertex hn i' (j.val + 1) (by omega),
              pathVertex hn i' j.val (Nat.le_of_lt j.isLt)) := by
          -- h : endpoints = (v, u), so (v,u) = (PV j, PV j+1), hence (u,v) = (PV j+1, PV j)
          have hep : endpoints hn (Sum.inl (i', j)) =
              (pathVertex hn i' j.val (Nat.le_of_lt j.isLt),
                pathVertex hn i' (j.val + 1) (by omega)) := rfl
          have : (v, u) = (pathVertex hn i' j.val (Nat.le_of_lt j.isLt),
              pathVertex hn i' (j.val + 1) (by omega)) := by
            simpa [endpoints] using h.symm
          obtain ⟨rfl, rfl⟩ := this
          rfl
        obtain ⟨rfl, rfl⟩ := this
        obtain ⟨rfl, _, _⟩ := (mem_segment_iff_pathVertex hn hlt _).mp hv
        have : ¬ (j₁.val < j.val + 1 ∧ j.val + 1 ≤ j₂.val) := fun hh =>
          hu ((mem_segment_iff_pathVertex hn hlt _).mpr ⟨rfl, hh.1, hh.2⟩)
        exact Or.inr (by
          have : j = j₂ := Fin.ext (by omega)
          simp [pathEdge, this])

theorem walk_stays_outside_segment {n : Nat} (hn : 1 ≤ n) {I : Set (Edge n)}
    {i : Fin 3} {j₁ j₂ : Fin n} (hlt : j₁.val < j₂.val)
    (hj₁ : pathEdge n i j₁ ∈ I) (hj₂ : pathEdge n i j₂ ∈ I)
    {u w : Vertex n} (hw : Walk hn I u w)
    (hu : u ∉ segmentBetween hn i j₁ j₂ hlt) :
    w ∉ segmentBetween hn i j₁ j₂ hlt := by
  induction hw with
  | refl => exact hu
  | step he hinc _ ih =>
      exact ih (fun hv =>
        match bridge_into_segment hn hlt hinc hu hv with
        | Or.inl heq => he (heq ▸ hj₁)
        | Or.inr heq => he (heq ▸ hj₂))

theorem not_walk_into_segment {n : Nat} (hn : 1 ≤ n) {I : Set (Edge n)}
    {i : Fin 3} {j₁ j₂ : Fin n} (hlt : j₁.val < j₂.val)
    (hj₁ : pathEdge n i j₁ ∈ I) (hj₂ : pathEdge n i j₂ ∈ I)
    {w : Vertex n} (hw : Walk hn I .source w) :
    w ∉ segmentBetween hn i j₁ j₂ hlt :=
  walk_stays_outside_segment hn hlt hj₁ hj₂ hw (source_not_mem_segment hn hlt)

theorem false_of_two_on_same_path {n : Nat} (hn : 1 ≤ n) {I : Set (Edge n)}
    {i : Fin 3} {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂)
    (hj₁ : pathEdge n i j₁ ∈ I) (hj₂ : pathEdge n i j₂ ∈ I)
    (hconn : ConnectedAfterDelete hn I) : False := by
  wlog hlt : j₁.val < j₂.val generalizing j₁ j₂
  · exact this (Ne.symm hne) hj₂ hj₁
      (lt_of_le_of_ne (le_of_not_gt hlt) (Fin.val_injective.ne (Ne.symm hne)))
  have hv : pathVertex hn i (j₁.val + 1) (by omega) ∈
      segmentBetween hn i j₁ j₂ hlt :=
    ⟨j₁.val + 1, by omega, by omega, by omega, rfl⟩
  exact not_walk_into_segment hn hlt hj₁ hj₂ (hconn Vertex.source _) hv

/-- Connectivity after deletion forbids two edges from the same parallel class. -/
theorem injOn_of_connected {n : Nat} (hn : 1 ≤ n) {I : Set (Edge n)}
    (hconn : ConnectedAfterDelete hn I) : InjOn (classLabel n) I := by
  intro e₁ he₁ e₂ he₂ hlab
  by_contra hne
  match e₁, e₂ with
  | Sum.inr _, Sum.inr _ => exact hne rfl
  | Sum.inr _, Sum.inl (i, _) =>
      have : (3 : Nat) = i.val := by
        simpa [classLabel, classOfLarge, Fin.ext_iff] using hlab
      omega
  | Sum.inl (i, _), Sum.inr _ =>
      have : i.val = (3 : Nat) := by
        simpa [classLabel, classOfLarge, Fin.ext_iff] using hlab
      omega
  | Sum.inl (i₁, j₁), Sum.inl (i₂, j₂) =>
      have hi : i₁ = i₂ := by
        apply classOfLarge_injective
        simpa [classLabel] using hlab
      subst hi
      exact false_of_two_on_same_path hn
        (fun h => hne (congrArg (Sum.inl ∘ (i₁, ·)) h)) he₁ he₂ hconn

end DualModel

end ThetaNNNOne
