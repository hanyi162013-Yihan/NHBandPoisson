module

public import NHBandPoisson.ConditionedObservationCouplingReadout

/-! A common coupling transfers an upper bound when membership in
the source events eventually implies membership in the target event. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem eventually_measureReal_lt_of_coupled_eventually_mem_imp
    {Ω Y : Type*} {X : ℕ → Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [∀ n, MeasurableSpace (X n)]
    (P : Measure Ω) [IsFiniteMeasure P] (μ : ∀ n, Measure (X n)) (ν : Measure Y)
    {π : ∀ n, Ω → X n} {τ : Ω → Y}
    (hπ : ∀ n, MeasurePreserving (π n) P (μ n)) (hτ : MeasurePreserving τ P ν)
    {E : ∀ n, Set (X n)} {D : Set Y} (hE : ∀ n, MeasurableSet (E n)) (hD : MeasurableSet D)
    (hAS : ∀ᵐ p ∂P, ∀ᶠ n in atTop, π n p ∈ E n → τ p ∈ D)
    {a : ℝ} (ha : ν.real D < a) :
    ∀ᶠ n in atTop, (μ n).real (E n) < a := by
  let U n := π n ⁻¹' E n
  let V := τ ⁻¹' D
  let T n := U n \ V
  have hT n : MeasurableSet (T n) := ((hπ n).measurable (hE n)).diff (hτ.measurable hD)
  have hMass n : P.real (U n) = (μ n).real (E n) := by
    rw [show U n = π n ⁻¹' E n from rfl, ← map_measureReal_apply (hπ n).measurable (hE n), (hπ n).map_eq]
  have hTarget : P.real V = ν.real D := by
    rw [show V = τ ⁻¹' D from rfl, ← map_measureReal_apply hτ.measurable hD, hτ.map_eq]
  have hEventually : ∀ᵐ p ∂P, ∀ᶠ n in atTop, p ∈ T n ↔ p ∈ (∅ : Set Ω) := by
    filter_upwards [hAS] with p hp
    filter_upwards [hp] with n hn
    exact ⟨fun h ↦ (h.2 (hn h.1)).elim, False.elim⟩
  have hSmall : Tendsto (fun n ↦ P.real (T n)) atTop (𝓝 0) := by
    simpa only [measureReal_empty] using tendsto_measureReal_of_coupled_eventually_mem_iff
      P (fun _ ↦ P) P (fun _ ↦ MeasurePreserving.id P) (MeasurePreserving.id P)
      hT MeasurableSet.empty hEventually
  have hUpper n : P.real (U n) ≤ P.real V + P.real (T n) := by
    have h : P.real (U n) - P.real V ≤ P.real (T n) := le_measureReal_sdiff
    linarith
  filter_upwards [hSmall.eventually (gt_mem_nhds (sub_pos.mpr ha))] with n hn
  rw [← hMass n]
  have h := hUpper n
  rw [hTarget] at h
  linarith

end NHBandPoisson
