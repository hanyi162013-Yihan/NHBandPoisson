module

public import NHBandPoisson.ExponentialParticipationExtremeJointLaw
public import NHBandPoisson.SphericalParticipationFluctuation
public import Mathlib.MeasureTheory.Measure.DiracProba

/-! For a complex spherical direction, the Gaussian participation
fluctuation is asymptotically independent of the entire extreme process. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal CompactlySupported Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

theorem tendsto_real_participationLinearizationError (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun W ↦ (unitExpSample W).real {x |
      ε < dist (exponentialParticipationLinearFluctuation W x)
        (sphericalParticipationFluctuation W (normalizeCoordinateWeights x))}) atTop (𝓝 0) := by
  let T (p : ℝ × ℝ) := dist p.1 p.2
  have hT : Continuous T := continuous_fst.dist continuous_snd
  let F (W : ℕ) (x : Fin W → ℝ) := (exponentialParticipationLinearFluctuation W x,
    sphericalParticipationFluctuation W (normalizeCoordinateWeights x))
  have hF W : Measurable (F W) := (continuous_exponentialParticipationLinearFluctuation W).measurable.prodMk
    ((continuous_sphericalParticipationFluctuation W).measurable.comp (measurable_normalizeCoordinateWeights W))
  let P W := (observationLaw (unitExpSample W) (hF W)).map T
  have hLimit : (participationGaussianLaw.map (fun x ↦ (x, x))).map T = diracProba (0 : ℝ) := by
    apply ProbabilityMeasure.toMeasure_injective
    have hD : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
    change ((participationGaussianLaw : Measure ℝ).map (fun x ↦ (x, x))).map T = Measure.dirac 0
    rw [Measure.map_map hT.measurable hD,
      show T ∘ (fun x : ℝ ↦ (x, x)) = (fun _ : ℝ ↦ (0 : ℝ)) from funext fun x ↦ dist_self x,
      Measure.map_const, measure_univ, one_smul]
  have hWeak : Tendsto P atTop (𝓝 (diracProba (0 : ℝ))) := by
    rw [← hLimit]
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      tendsto_linearAndSphericalParticipationFluctuationLaw hT
  have hBoundary : (diracProba (0 : ℝ) : Measure ℝ) (frontier (Ioi ε)) = 0 := by
    rw [frontier_Ioi]
    simp [hε.ne]
  have hLimitEvent : (diracProba (0 : ℝ) : Measure ℝ) (Ioi ε) = 0 := by
    simp [not_lt_of_ge hε.le]
  have hMass := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hWeak hBoundary
  rw [hLimitEvent] at hMass
  have hReal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hMass
  have hEq W : (P W : Measure ℝ) (Ioi ε) =
      unitExpSample W {x | ε < dist (F W x).1 (F W x).2} := by
    change ((unitExpSample W).map (F W)).map T (Ioi ε) = _
    rw [Measure.map_map hT.measurable (hF W),
      Measure.map_apply (hT.measurable.comp (hF W)) measurableSet_Ioi]
    rfl
  simpa only [Function.comp_def, hEq, ENNReal.toReal_zero, measureReal_def, F] using hReal

def sphericalParticipationExtreme (W : ℕ) (u : Fin W → ℝ) : ℝ × ExtremeCoordinateProcess :=
  (sphericalParticipationFluctuation W u, centeredSphericalCoordinateProcess W u)

theorem continuous_sphericalParticipationExtreme (W : ℕ) :
    Continuous (sphericalParticipationExtreme W) :=
  (continuous_sphericalParticipationFluctuation W).prodMk (continuous_centeredSphericalCoordinateProcess W)

def sphericalParticipationExtremeLaw (W : ℕ) : ProbabilityMeasure (ℝ × ExtremeCoordinateProcess) :=
  observationLaw (sphericalCoordinateShareLaw W) (continuous_sphericalParticipationExtreme W).measurable

theorem tendsto_sphericalParticipationExtremeLaw :
    Tendsto sphericalParticipationExtremeLaw atTop (𝓝 participationExtremeLimitLaw) := by
  let F (W : ℕ) (x : Fin W → ℝ) :=
    (exponentialParticipationLinearFluctuation W x, centeredExponentialCoordinateProcess W x)
  let G (W : ℕ) := sphericalParticipationExtreme W ∘ normalizeCoordinateWeights
  have hF W : Measurable (F W) := (continuous_exponentialParticipationLinearFluctuation W).measurable.prodMk
    (continuous_centeredExponentialCoordinateProcess W).measurable
  have hG W : Measurable (G W) := (continuous_sphericalParticipationExtreme W).measurable.comp
    (measurable_normalizeCoordinateWeights W)
  have h := tendsto_realExtremeObservationLaw_of_close unitExpSample hF hG participationExtremeLimitLaw_innerRegular
    tendsto_exponentialParticipationExtremeLaw tendsto_real_participationLinearizationError
    tendsto_real_laplace_centeredCoordinateDifference_gt
  have hLaw W : observationLaw (unitExpSample W) (hG W) = sphericalParticipationExtremeLaw W := by
    apply ProbabilityMeasure.toMeasure_injective
    change (unitExpSample W).map (sphericalParticipationExtreme W ∘ normalizeCoordinateWeights) =
      (sphericalCoordinateShareLaw W).map (sphericalParticipationExtreme W)
    rw [← Measure.map_map (continuous_sphericalParticipationExtreme W).measurable
      (measurable_normalizeCoordinateWeights W), sphericalCoordinateShareLaw_eq_map_unitExpSample]
  simpa only [hLaw] using h

end NHBandPoisson
