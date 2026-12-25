module

public import NHBandPoisson.UniformPrescribedTracePoisson
public import NHBandPoisson.RingOpenPoissonTraceJointLaw
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Mixtures of prescribed traces with arbitrary probability weights
inside the growing admissible window have the same Poisson limit. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Metric
open scoped Topology ENNReal

namespace NHBandPoisson

def traceMixtureSpectralPointProcessLaw {W L : ℕ}
    (M : Measure (BandMatrix W L)) [IsProbabilityMeasure M]
    (ρ : Measure ℂ) [IsProbabilityMeasure ρ] (z : ℂ) :
    ProbabilityMeasure PlanarVagueMeasure :=
  ⟨(ρ ⊗ₘ traceConditionedMatrixKernel M).map
    (scaledSpectralConfiguration (Real.sqrt (((W*L:ℕ):ℝ)*bulkMeanDensityLimit W z)) z ∘ Prod.snd),
    inferInstance⟩

set_option maxHeartbeats 4000000 in
theorem dist_integral_traceMixtureSpectralPointProcessLaw_le {W L : ℕ}
    (M : Measure (BandMatrix W L)) [IsProbabilityMeasure M]
    (ρ : Measure ℂ) [IsProbabilityMeasure ρ] (z : ℂ)
    (f : BoundedContinuousFunction PlanarVagueMeasure ℝ) (c C : ℝ)
    (h : ∀ᵐ t ∂ρ, dist (∫ x, f x ∂traceConditionedSpectralPointProcessLaw M z t) c ≤ C) :
    dist (∫ x, f x ∂traceMixtureSpectralPointProcessLaw M ρ z) c ≤ C := by
  let K := traceConditionedMatrixKernel M
  let S := scaledSpectralConfiguration (W := W) (L := L)
    (Real.sqrt (((W*L:ℕ):ℝ)*bulkMeanDensityLimit W z)) z
  have hS : Measurable S := measurable_scaledSpectralConfiguration _ _
  let g (p : ℂ × BandMatrix W L) := f (S p.2)
  have hg : Measurable g := f.continuous.measurable.comp (hS.comp measurable_snd)
  have hI : Integrable g (ρ ⊗ₘ K) := Integrable.of_bound hg.aestronglyMeasurable ‖f‖
    (ae_of_all _ fun p ↦ f.norm_coe_le_norm (S p.2))
  let H (t : ℂ) := ∫ A, f (S A) ∂K t
  have hH : Integrable H ρ := hI.integral_compProd
  have hH₀ (t : ℂ) : H t = ∫ x, f x ∂traceConditionedSpectralPointProcessLaw M z t := by
    change _ = ∫ x, f x ∂(K t).map S
    rw [integral_map hS.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have hMix : (∫ x, f x ∂traceMixtureSpectralPointProcessLaw M ρ z) = ∫ t, H t ∂ρ := by
    change (∫ x, f x ∂(ρ ⊗ₘ K).map (S ∘ Prod.snd)) = _
    rw [integral_map (hS.comp measurable_snd).aemeasurable f.continuous.measurable.aestronglyMeasurable]
    exact Measure.integral_compProd hI
  rw [hMix,Real.dist_eq,← show (∫ _ : ℂ, c ∂ρ) = c by simp,
    ← integral_sub hH (integrable_const c),← Real.norm_eq_abs]
  have hBound : ∀ᵐ t ∂ρ, ‖H t-c‖ ≤ C := h.mono fun t ht ↦ by
    rwa [hH₀,Real.norm_eq_abs,← Real.dist_eq]
  simpa using norm_integral_le_of_norm_le_const hBound

def BulkTraceMixturePoissonLimit : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (W L : ℕ → ℕ),
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ R : ℕ → ℝ, (∀ n, 1 ≤ R n) →
    Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (R n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ) (ρ : ℕ → ProbabilityMeasure ℂ), (∀ n, z n ∈ bulk δ) →
    (∀ n, ∀ᵐ t ∂(ρ n : Measure ℂ), (z n,t) ∈ PrescribedTraceDomain (W n) (L n) δ (R n)) →
    Tendsto (fun n ↦ traceMixtureSpectralPointProcessLaw (centeredRingLaw (W n) (L n))
      (ρ n : Measure ℂ) (z n)) atTop (𝓝 unitPlanarPoissonLaw) ∧
    Tendsto (fun n ↦ traceMixtureSpectralPointProcessLaw (centeredOpenLaw (W n) (L n))
      (ρ n : Measure ℂ) (z n)) atTop (𝓝 unitPlanarPoissonLaw)

set_option maxHeartbeats 4000000 in
theorem bulkTraceMixturePoissonLimit_of_prescribedTraceLimit
    (h : BulkPrescribedTracePoissonLimit) : BulkTraceMixturePoissonLimit := by
  intro δ hδ hδ' W L hW hL hN hScale R hR hGrowth z ρ hz hρ
  constructor
  · apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_uniform_prescribedTracePoissonTests h hδ hδ' W L hW hL hN hScale
      R hR hGrowth f (half_pos hε)] with n hn
    have hB := dist_integral_traceMixtureSpectralPointProcessLaw_le
      (centeredRingLaw (W n) (L n)) (ρ n : Measure ℂ) (z n) f (∫ x, f x ∂unitPlanarPoissonLaw)
      (ε/2) ((hρ n).mono fun t ht ↦ (hn (z n,t) ht).1.le)
    exact hB.trans_lt (half_lt_self hε)
  · apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_uniform_prescribedTracePoissonTests h hδ hδ' W L hW hL hN hScale
      R hR hGrowth f (half_pos hε)] with n hn
    have hB := dist_integral_traceMixtureSpectralPointProcessLaw_le
      (centeredOpenLaw (W n) (L n)) (ρ n : Measure ℂ) (z n) f (∫ x, f x ∂unitPlanarPoissonLaw)
      (ε/2) ((hρ n).mono fun t ht ↦ (hn (z n,t) ht).2.le)
    exact hB.trans_lt (half_lt_self hε)

end NHBandPoisson
