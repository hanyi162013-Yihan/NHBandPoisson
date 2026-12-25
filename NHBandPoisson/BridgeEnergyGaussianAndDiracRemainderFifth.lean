module

public import NHBandPoisson.GaussianRealCenteredOrdinaryMoments
public import NHBandPoisson.PoissonSwitchBridgeEnergyCenteredBlocks

/-! The Gaussian reference has a scaled fifth absolute moment and the
mean-corrected reference can be viewed as having a deterministic remainder. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace NHBandPoisson

def standardGaussianAbsoluteFifthMoment : ℝ := ∫ x, |x|^5 ∂gaussianReal 0 1

theorem standardGaussianAbsoluteFifthMoment_nonneg : 0 ≤ standardGaussianAbsoluteFifthMoment :=
  integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _

namespace PlanarPoissonSample

theorem integrable_and_integral_abs_fifth_gaussian_remainder (N : ℕ) :
    let R := (poissonSwitchBridgeEnergyGaussianRemainderLaw N : Measure ℝ)
    let m := poissonSwitchBridgeEnergyOmittedMean N
    let V := poissonSwitchBridgeEnergyOmittedVariance N
    Integrable (fun x ↦ |x-m|^5) R ∧
      (∫ x, |x-m|^5 ∂R) = standardGaussianAbsoluteFifthMoment*(Real.sqrt V)^5 := by
  intro R m V
  let ν := gaussianReal 0 V.toNNReal
  let γ := gaussianReal 0 1
  let S := Real.sqrt V
  let Z (x : ℝ) := x-m
  let W (x : ℝ) := S*x
  let F (x : ℝ) := |x|^5
  have hV : 0 ≤ V := poissonSwitchBridgeEnergyOmittedVariance_nonneg N
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hZ : Measurable Z := measurable_id.sub_const _
  have hW : Measurable W := measurable_id.const_mul _
  have hF : Measurable F := continuous_abs.measurable.pow_const _
  have hMapZ : R.map Z = ν := by
    change (gaussianReal m V.toNNReal).map (fun x ↦ x-m) = _
    rw [gaussianReal_map_sub_const,sub_self]
  have hMapW : γ.map W = ν := gaussianReal_map_sqrt_mul_standard hV
  have hI : Integrable F γ := by
    have h := (memLp_id_gaussianReal 5 : MemLp id 5 γ).integrable_norm_pow' (μ:=γ)
    simpa only [F,Real.norm_eq_abs,id_eq] using h
  have hEq (x : ℝ) : F (W x) = S^5*F x := by
    unfold F W
    rw [abs_mul,abs_of_nonneg hS,mul_pow]
  have hν : Integrable F ν := by
    rw [← hMapW,integrable_map_measure hF.aestronglyMeasurable hW.aemeasurable]
    change Integrable (fun x ↦ F (W x)) γ
    simp_rw [hEq]
    exact hI.const_mul _
  refine ⟨(show MeasurePreserving Z R ν from ⟨hZ,hMapZ⟩).integrable_comp_of_integrable hν,?_⟩
  change (∫ x, F (Z x) ∂R) = _
  rw [← integral_map hZ.aemeasurable hF.aestronglyMeasurable,hMapZ,← hMapW,
    integral_map hW.aemeasurable hF.aestronglyMeasurable]
  change (∫ x, F (W x) ∂γ) = _
  simp_rw [hEq,integral_const_mul]
  exact mul_comm _ _

def poissonSwitchBridgeEnergyDiracRemainderLaw (N : ℕ) : ProbabilityMeasure ℝ :=
  ⟨Measure.dirac (poissonSwitchBridgeEnergyOmittedMean N),inferInstance⟩

theorem poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw_eq_diracRemainder (N : ℕ) :
    poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw N =
      poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N (poissonSwitchBridgeEnergyDiracRemainderLaw N) := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let X := poissonSwitchBridgeEnergyPartialSum N
  let c := (4/Real.pi)⁻¹
  let m := poissonSwitchBridgeEnergyOmittedMean N
  let F (f : C(unitInterval, ℝ) × ℝ) := c*(X f.1+f.2)
  have hX : Measurable X := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable
  have hF : Measurable F := ((hX.comp measurable_fst).add measurable_snd).const_mul _
  change (μ.map (fun f ↦ c*X f)).map (fun x ↦ x+c*m) = (μ.prod (Measure.dirac m)).map F
  have hM : Measurable (fun f : C(unitInterval, ℝ) ↦ (f,m)) := measurable_id.prodMk measurable_const
  have hA : Measurable (fun x : ℝ ↦ x+c*m) := measurable_id.add_const _
  rw [Measure.prod_dirac,Measure.map_map hF hM,Measure.map_map hA (hX.const_mul _)]
  congr 1
  funext f
  change c*X f+c*m = c*(X f+m)
  ring

end PlanarPoissonSample

end NHBandPoisson
