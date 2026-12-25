module

public import NHBandPoisson.SelectedGaussianBlockArrayLaw
public import NHBandPoisson.ComplexGaussianProjectionLimit
public import NHBandPoisson.CoordinatewiseNormalizedObservation

/-! In the joint wide-block limit the Gaussian innovations for marks in
different blocks have zero cross-covariance, while coincident block
choices retain their full complex Gram covariance. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [PseudoMetrizableSpace X]

set_option maxHeartbeats 5500000 in
theorem tendsto_normalizedSharedBlockProjectionFamily_with_geometry
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (W L : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {g : ∀ n, Ω n → X} (hg : ∀ n, Measurable (g n))
    {b : ∀ n, I → Ω n → Fin (L n)} (hb : ∀ n j, Measurable (b n j))
    {a : ∀ n, Ω n → I → Fin (W n + 2) → ℂ} (ha : ∀ n, Measurable (a n))
    {Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))}
    (hQ : Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk
      ((continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
        (measurable_directionsSupportedOnSelectedBlocks (Measurable.of_eval (hb n)) (ha n))))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw ((μ n).prod (gaussianBlockArrayLaw (W n) (L n)))
      (((hg n).comp measurable_fst).prodMk (measurable_normalizedSharedBlockProjectionFamily_of_selectors (hb n) (ha n))))
        atTop (𝓝 (squaredComplexGaussianMarkedLaw Q)) := by
  classical
  let : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric _
  let C n := Fin (L n) → Fin (W n + 2) → ℂ
  let J n := Fin (L n) × Fin (W n + 2)
  let V n := Ω n × C n
  let γ n := Measure.pi (fun _ : Fin (W n + 2) ↦ circularGaussian (1 / 2))
  let κ n := gaussianBlockArrayLaw (W n) (L n)
  let ν n : Measure (V n) := (μ n).prod (κ n)
  have hν n : IsProbabilityMeasure (ν n) := by dsimp [ν]; infer_instance
  let w n (x : Ω n) := directionsSupportedOnSelectedBlocks (fun j ↦ b n j x) (a n x)
  have hw n : Measurable (w n) := measurable_directionsSupportedOnSelectedBlocks (Measurable.of_eval (hb n)) (ha n)
  let S n (p : V n) := (p.1, flattenGaussianBlockArray p.2)
  let H n (p : Ω n × (J n → ℂ)) := (g n p.1, projectionFamilySquaredShares (w n p.1) p.2)
  let F n := H n ∘ S n
  let D n (p : V n) j := gaussianDirectionAverage (p.2 (b n j p.1))
  have hS n : MeasurePreserving (S n) (ν n) ((μ n).prod (Measure.pi (fun _ : J n ↦ circularGaussian (1 / 2)))) :=
    (MeasurePreserving.id (μ n)).prod (measurePreserving_flattenGaussianBlockArray (W n) (L n))
  have hH n : Measurable (H n) := ((hg n).comp measurable_fst).prodMk
    (continuous_projectionFamilySquaredShares_joint.measurable.comp (((hw n).comp measurable_fst).prodMk measurable_snd))
  have hF n : Measurable (F n) := (hH n).comp (hS n).measurable
  have hD n : Measurable (D n) := Measurable.of_eval fun j ↦
    (measurable_gaussianDirectionAverage _).comp (measurable_eval_selectedBlockArray (hb n j))
  have hObs n : observationLaw (ν n) (hF n) = squaredComplexGaussianMarkedLaw
      (observationLaw (μ n) ((hg n).prodMk ((continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp (hw n)))) := by
    have h := observationLaw_projectionFamilySquaredShares_eq_squaredComplexGaussianMarkedLaw (μ n) (1 / 2) (hg n) (hw n)
    rw [← h]
    apply ProbabilityMeasure.toMeasure_injective
    change (ν n).map (H n ∘ S n) = ((μ n).prod (Measure.pi (fun _ : J n ↦ circularGaussian (1 / 2)))).map (H n)
    rw [← Measure.map_map (hH n) (hS n).measurable, (hS n).map_eq]
  have hNum : Tendsto (fun n ↦ observationLaw (ν n) (hF n)) atTop (𝓝 (squaredComplexGaussianMarkedLaw Q)) :=
    (continuous_squaredComplexGaussianMarkedLaw.continuousAt.tendsto.comp hQ).congr fun n ↦ (hObs n).symm
  have hFar (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (ν n).real {p | ε ≤ dist (D n p) (fun _ ↦ 1)}) atTop (𝓝 0) := by
    let E n (j : I) : Set (V n) := {p | ε ≤ dist (D n p j) 1}
    have hEach j : Tendsto (fun n ↦ (ν n).real (E n j)) atTop (𝓝 0) := by
      have h := (tendsto_real_gaussianDirectionAverage_far hε).comp ((tendsto_add_atTop_nat 2).comp hW)
      refine h.congr fun n ↦ ?_
      let B : Set (Fin (W n + 2) → ℂ) := {z | ε ≤ dist (gaussianDirectionAverage z) 1}
      have hB : MeasurableSet B := measurableSet_le measurable_const
        ((measurable_gaussianDirectionAverage _).dist measurable_const)
      have hE : MeasurePreserving (fun p : V n ↦ p.2 (b n j p.1)) (ν n) (γ n) :=
        measurePreserving_eval_selectedGaussianBlockArray (μ n) (hb n j)
      change (γ n).real B = (ν n).real ((fun p : V n ↦ p.2 (b n j p.1)) ⁻¹' B)
      rw [← map_measureReal_apply hE.measurable hB, hE.map_eq]
    have hSum : Tendsto (fun n ↦ ∑ j, (ν n).real (E n j)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ ↦ hEach j)
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hSum
    refine Eventually.of_forall fun n ↦ (measureReal_mono ?_).trans (measureReal_iUnion_fintype_le (E n))
    intro p hp
    change ε ≤ dist (D n p) (fun _ ↦ 1) at hp
    by_contra h
    apply (not_lt_of_ge hp)
    apply (dist_pi_lt_iff hε).mpr
    intro j
    exact lt_of_not_ge fun hFar ↦ h (mem_iUnion.mpr ⟨j, hFar⟩)
  have h := tendsto_coordinatewiseReciprocalScaleObservation ν hF hD hNum hFar
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change (ν n).map (coordinatewiseReciprocalScaleObservation ∘ fun p ↦ (F n p, D n p)) =
    (ν n).map (fun p : V n ↦ (g n p.1, normalizedSharedBlockProjectionFamily (fun j ↦ b n j p.1) (a n p.1) p.2))
  congr 1
  funext p
  refine Prod.ext rfl ?_
  funext j
  change (D n p j)⁻¹ * ‖complexProjectionFamily (w n p.1) (flattenGaussianBlockArray p.2) j‖ ^ 2 =
    ‖complexProjectionFamily (a n p.1) (p.2 (b n j p.1)) j‖ ^ 2 / D n p j
  rw [show complexProjectionFamily (w n p.1) (flattenGaussianBlockArray p.2) j =
    complexProjectionFamily (a n p.1) (p.2 (b n j p.1)) j from
    complexProjectionFamily_directionsSupportedOnSelectedBlocks _ _ _ _]
  ring

end NHBandPoisson
