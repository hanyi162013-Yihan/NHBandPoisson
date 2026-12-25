module

public import NHBandPoisson.ComplexGaussianSquaredMarkLaw
public import NHBandPoisson.ScalarNormalizedObservation

/-! Converging Gram data jointly with geometry determine the limiting
normalized projections when the size of the Gaussian block grows. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [PseudoMetrizableSpace X]

set_option maxHeartbeats 4600000 in
theorem tendsto_normalizedProjectionFamily_with_geometry
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (W : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {g : ∀ n, Ω n → X} (hg : ∀ n, Measurable (g n))
    {a : ∀ n, Ω n → I → Fin (W n + 2) → ℂ} (ha : ∀ n, Measurable (a n))
    {Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))}
    (hQ : Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk
      ((continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp (ha n)))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw ((μ n).prod (Measure.pi (fun _ : Fin (W n + 2) ↦ circularGaussian (1 / 2))))
      (((hg n).comp measurable_fst).prodMk ((measurable_normalizedProjectionFamily_joint (W n)).comp
        (((ha n).comp measurable_fst).prodMk measurable_snd))))
      atTop (𝓝 (squaredComplexGaussianMarkedLaw Q)) := by
  let : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric _
  let V n := Ω n × (Fin (W n + 2) → ℂ)
  let γ n := Measure.pi (fun _ : Fin (W n + 2) ↦ circularGaussian (1 / 2))
  let ν n : Measure (V n) := (μ n).prod (γ n)
  have hν n : IsProbabilityMeasure (ν n) := by dsimp [ν, γ]; infer_instance
  let F n (p : V n) := (g n p.1, projectionFamilySquaredShares (a n p.1) p.2)
  let D n (p : V n) := gaussianDirectionAverage p.2
  have hF n : Measurable (F n) := ((hg n).comp measurable_fst).prodMk
    (continuous_projectionFamilySquaredShares_joint.measurable.comp (((ha n).comp measurable_fst).prodMk measurable_snd))
  have hD n : Measurable (D n) := (measurable_gaussianDirectionAverage _).comp measurable_snd
  have hNum : Tendsto (fun n ↦ observationLaw (ν n) (hF n)) atTop (𝓝 (squaredComplexGaussianMarkedLaw Q)) :=
    (continuous_squaredComplexGaussianMarkedLaw.continuousAt.tendsto.comp hQ).congr fun n ↦
      (observationLaw_projectionFamilySquaredShares_eq_squaredComplexGaussianMarkedLaw (μ n) (1 / 2) (hg n) (ha n)).symm
  have hFar ε (hε : 0 < ε) : Tendsto (fun n ↦ (ν n).real {p | ε ≤ dist (D n p) 1}) atTop (𝓝 0) := by
    have h := (tendsto_real_gaussianDirectionAverage_far hε).comp ((tendsto_add_atTop_nat 2).comp hW)
    refine h.congr fun n ↦ ?_
    let B : Set (Fin (W n + 2) → ℂ) := {z | ε ≤ dist (gaussianDirectionAverage z) 1}
    have hB : MeasurableSet B := measurableSet_le measurable_const
      ((measurable_gaussianDirectionAverage _).dist measurable_const)
    change (γ n).real B = (ν n).real (Prod.snd ⁻¹' B)
    rw [← map_measureReal_apply measurable_snd hB, (measurePreserving_snd (μ := μ n) (ν := γ n)).map_eq]
  have h := tendsto_reciprocalScaleObservation_of_denominator_one ν hF hD hNum hFar
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change (ν n).map (reciprocalScaleObservation ∘ fun p ↦ (F n p, D n p)) =
    (ν n).map (fun (p : V n) ↦ (g n p.1, normalizedProjectionFamily (W n) (a n p.1) p.2))
  congr 1
  funext p
  change (g n p.1, (D n p)⁻¹ • projectionFamilySquaredShares (a n p.1) p.2) =
    (g n p.1, normalizedProjectionFamily (W n) (a n p.1) p.2)
  refine Prod.ext rfl ?_
  funext j
  change (D n p)⁻¹ * projectionFamilySquaredShares (a n p.1) p.2 j =
    projectionFamilySquaredShares (a n p.1) p.2 j / D n p
  ring

end NHBandPoisson
