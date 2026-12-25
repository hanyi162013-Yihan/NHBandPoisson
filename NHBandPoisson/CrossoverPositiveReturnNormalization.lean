module

public import NHBandPoisson.CrossoverReturnWeightedLimit

/-! Positive limiting return factors have a strictly positive
normalization, so convergence of weighted tests also gives convergence
of their normalized expectations. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 3200000 in
theorem tendsto_crossoverReturnNormalizedTest_of_pos
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {P : ℕ→ProbabilityMeasure (X×ℝ)} {Q : ProbabilityMeasure (X×ℝ)}
    (h : Tendsto P atTop (𝓝 Q)) {B : ℝ}
    (hB : ∀ᶠ n in atTop,Integrable (fun x : X×ℝ ↦ x.2^2) (P n:Measure (X×ℝ)) ∧
      (∫ x : X×ℝ,x.2^2 ∂(P n:Measure (X×ℝ)))≤B)
    (hQ : ∀ᵐ x : X×ℝ ∂(Q:Measure (X×ℝ)),0<x.2)
    (f : BoundedContinuousFunction X ℂ) :
    Tendsto (fun n ↦
      (∫ x : X×ℝ,(x.2:ℂ)*f x.1 ∂(P n:Measure (X×ℝ)))/
      (∫ x : X×ℝ,(x.2:ℂ) ∂(P n:Measure (X×ℝ)))) atTop
      (𝓝 ((∫ x : X×ℝ,(x.2:ℂ)*f x.1 ∂(Q:Measure (X×ℝ)))/
        (∫ x : X×ℝ,(x.2:ℂ) ∂(Q:Measure (X×ℝ))))) := by
  let μ := (Q:Measure (X×ℝ))
  have hI : Integrable (fun x : X×ℝ ↦ (x.2:ℂ)) μ := by
    simpa only [BoundedContinuousFunction.const_apply,mul_one] using
      (integrable_and_tendsto_crossoverReturnWeightedTest h hB (BoundedContinuousFunction.const X (1:ℂ))).1
  have hR : Integrable (fun x : X×ℝ ↦ x.2) μ := by
    exact hI.re
  have hPos : 0<(∫ x : X×ℝ,x.2 ∂μ) := by
    rw [integral_pos_iff_support_of_nonneg_ae (hQ.mono fun _ hx ↦ hx.le) hR]
    have hS : Function.support (Prod.snd : X×ℝ→ℝ)=ᵐ[μ] univ :=
      hQ.mono fun x hx ↦ by simp [Function.mem_support,hx.ne']
    rw [measure_congr hS,measure_univ]
    exact zero_lt_one
  apply tendsto_crossoverReturnNormalizedTest h hB _ f
  rw [integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.mpr hPos.ne'

end NHBandPoisson
