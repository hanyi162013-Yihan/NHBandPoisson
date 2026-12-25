module

public import NHBandPoisson.CrossoverArcMassAngleFields
public import NHBandPoisson.CrossoverArcSampledPathTests

/-! The sampled arc determinant can be tested against law limits of
the scalar mass and winding paths in their original coordinates. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "PC" => C(unitInterval,ℂ)

theorem tendsto_integral_crossoverArcMassAngleSampledPathBorder_test (a : ℝ) (ha : 0<a)
    (r s : ℂ) (hrs : r*s≠0) (d : ℝ) (N : ℕ→ℕ) (hN : Tendsto N atTop atTop)
    {μ : ℕ→ProbabilityMeasure (P×P)} {μ₀ : ProbabilityMeasure (P×P)}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) (ψ : ℂ→ᵇℂ) :
    let f := crossoverArcMassAngleFields a ha
    Tendsto (fun n ↦ ∫ x,ψ (crossoverArcSampledPathBorder r s d (f x) (N n)) ∂(μ n : Measure (P×P)))
      atTop (𝓝 (∫ x,ψ (crossoverArcPathResponse r s d (f x)) ∂(μ₀ : Measure (P×P)))) := by
  intro f
  have hf : Continuous f := continuous_crossoverArcMassAngleFields a ha
  have hMap : Tendsto (fun n ↦ (μ n).map f) atTop (𝓝 (μ₀.map f)) :=
    (ProbabilityMeasure.continuous_map hf).continuousAt.tendsto.comp hμ
  have h := tendsto_integral_crossoverArcSampledPathBorder_test r s hrs d N hN hMap ψ
  have hFinite (n : ℕ) : AEStronglyMeasurable
      (fun x : PC×PC ↦ ψ (crossoverArcSampledPathBorder r s d x (N n)))
      (((μ n).map f : ProbabilityMeasure (PC×PC)) : Measure (PC×PC)) :=
    (ψ.continuous.comp (continuous_crossoverArcSampledPathBorder r s d (N n))).aestronglyMeasurable
  have hLimit : AEStronglyMeasurable
      (fun x : PC×PC ↦ ψ (crossoverArcPathResponse r s d x))
      ((μ₀.map f : ProbabilityMeasure (PC×PC)) : Measure (PC×PC)) :=
    (ψ.continuous.comp (continuous_crossoverArcPathResponse r s hrs d)).aestronglyMeasurable
  simp_rw [ProbabilityMeasure.toMeasure_map] at h
  simpa only [integral_map hf.measurable.aemeasurable (hFinite _),
    integral_map hf.measurable.aemeasurable hLimit] using h

end NHBandPoisson
