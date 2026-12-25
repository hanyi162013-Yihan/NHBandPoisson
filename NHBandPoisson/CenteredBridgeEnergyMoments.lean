module

public import NHBandPoisson.BridgeEnergyMeanMixedMoment
public import NHBandPoisson.PoissonSwitchBridgeEnergySecondMoment
public import NHBandPoisson.UnitIntervalNormalizedMassGaps
public import NHBandPoisson.RingBlockMassBridgeCovariance

/-! The spatially centered bridge energy has mean variance rate over
twelve and variance the squared variance rate over three hundred sixty. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

theorem unitIntervalPathMean_sq_eq_unitIntervalPathEnergy (f : C(unitInterval, ℝ)) :
    unitIntervalPathMean (f ^ 2) = unitIntervalPathEnergy f := by
  rw [unitIntervalPathMean_eq_integral, unitIntervalPathEnergy]
  rfl

theorem unitIntervalPathEnergy_centeredPath (f : C(unitInterval, ℝ)) :
    unitIntervalPathEnergy (unitIntervalCenteredPath f) =
      unitIntervalPathEnergy f - (unitIntervalPathMean f) ^ 2 := by
  let m := unitIntervalPathMean f
  have he : (unitIntervalCenteredPath f) ^ 2 = f ^ 2 - (2 * m) • f + m ^ 2 • (1 : C(unitInterval, ℝ)) := by
    ext t
    simp only [ContinuousMap.pow_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.one_apply, unitIntervalCenteredPath_apply]
    dsimp only [m]
    ring
  simp only [← unitIntervalPathMean_sq_eq_unitIntervalPathEnergy]
  rw [he]
  simp only [map_add, map_sub, map_smul, unitIntervalPathMean_one, smul_eq_mul, mul_one]
  dsimp only [m]
  ring

namespace PlanarPoissonSample

theorem bridge_centeredEnergy_moments :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let E := fun f ↦ unitIntervalPathEnergy (unitIntervalCenteredPath f)
    Integrable E μ ∧ Integrable (fun f ↦ (E f) ^ 2) μ ∧
      (∫ f, E f ∂μ) = poissonSwitchVarianceRate / 12 ∧
      (∫ f, (E f) ^ 2 ∂μ) = poissonSwitchVarianceRate ^ 2 * (7 / 720) := by
  intro μ E
  let M := unitIntervalPathMean
  let H := unitIntervalPathEnergy
  let : IsGaussian μ := isGaussian_poissonSwitchBrownianBridgePathLaw
  have hM : HasGaussianLaw (fun f ↦ M f) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun M
  have hM₂ := hM.memLp_two.integrable_sq
  have hM₄ := integrable_four_of_hasGaussianLaw hM
  have hM₀ : (∫ f, M f ∂μ) = 0 := integral_bridge_continuousLinearMap_zero M
  have hMeanSq : (∫ f, (M f) ^ 2 ∂μ) = poissonSwitchVarianceRate / 12 := integral_bridge_sq_mean
  have hMeanFourth : (∫ f, (M f) ^ 4 ∂μ) = 3 * (poissonSwitchVarianceRate / 12) ^ 2 := by
    have hVar : variance (fun f ↦ M f) μ = poissonSwitchVarianceRate / 12 := variance_bridge_spatialMean
    rw [integral_four_of_hasGaussianLaw_mean_zero hM hM₀, hVar]
  obtain ⟨hH, hMean⟩ := integrable_unitIntervalPathEnergy_and_integral_poissonSwitchBrownianBridgePathLaw
  obtain ⟨hH₂, hSq⟩ := integrable_energy_sq_and_integral_poissonSwitchBrownianBridgePathLaw
  obtain ⟨hHM, hMixed⟩ := integrable_and_integral_bridgeEnergy_mul_spatialMean_sq
  change Integrable H μ at hH
  change Integrable (fun f ↦ (H f) ^ 2) μ at hH₂
  change Integrable (fun f ↦ H f * (M f) ^ 2) μ at hHM
  change (∫ f, (H f) ^ 2 ∂μ) = _ at hSq
  change (∫ f, H f * (M f) ^ 2 ∂μ) = _ at hMixed
  have he (f : C(unitInterval, ℝ)) : E f = H f - (M f) ^ 2 := unitIntervalPathEnergy_centeredPath f
  have hs (f : C(unitInterval, ℝ)) :
      (E f) ^ 2 = (H f) ^ 2 - 2 * (H f * (M f) ^ 2) + (M f) ^ 4 := by
    rw [he]
    ring
  refine ⟨(hH.sub hM₂).congr (ae_of_all _ fun f ↦ (he f).symm),
    ((hH₂.sub (hHM.const_mul 2)).add hM₄).congr (ae_of_all _ fun f ↦ (hs f).symm), ?_, ?_⟩
  · simp_rw [he]
    rw [integral_sub hH hM₂, hMean, hMeanSq]
    ring
  · simp_rw [hs]
    have h₂ : Integrable (fun f ↦ 2 * (H f * (M f) ^ 2)) μ := hHM.const_mul 2
    have hD : Integrable (fun f ↦ (H f) ^ 2 - 2 * (H f * (M f) ^ 2)) μ := hH₂.sub h₂
    rw [integral_add hD hM₄, integral_sub hH₂ h₂,
      integral_const_mul, hSq, hMixed, hMeanFourth]
    ring

end PlanarPoissonSample

open PlanarPoissonSample

def quadraticRingCenteredBridgeEnergyLaw (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) : ProbabilityMeasure ℝ :=
  (quadraticRingCenteredBridgeLaw q hq hq').map unitIntervalPathEnergy

theorem quadraticRingCenteredBridgeEnergyLaw_moments {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    let μ := (quadraticRingCenteredBridgeEnergyLaw q hq hq' : Measure ℝ)
    let τ := 1 / (2 * (1 - q) / 3)
    Integrable id μ ∧ Integrable (fun x ↦ x ^ 2) μ ∧
      (∫ x, x ∂μ) = τ / 12 ∧ (∫ x, x ^ 2 ∂μ) = τ ^ 2 * (7 / 720) := by
  intro μ τ
  let X := C(unitInterval, ℝ)
  let Q := (poissonSwitchBrownianBridgePathLaw : Measure X)
  let c := quadraticRingBridgeScale q
  let S := c • unitIntervalCenteredPath
  let E (f : X) := unitIntervalPathEnergy (unitIntervalCenteredPath f)
  let F (f : X) := c ^ 2 * E f
  have hS : Measurable S := S.continuous.measurable
  have hE := continuous_unitIntervalPathEnergy.measurable
  have hF : Measurable F := (hE.comp unitIntervalCenteredPath.continuous.measurable).const_mul _
  have he : μ = Q.map F := by
    change ((quadraticRingCenteredBridgeLaw q hq hq' : Measure X).map unitIntervalPathEnergy) = _
    rw [toMeasure_quadraticRingCenteredBridgeLaw_eq hq hq', Measure.map_map hE hS]
    congr 1
    funext f
    exact unitIntervalPathEnergy_smul c (unitIntervalCenteredPath f)
  have hScale : c ^ 2 * poissonSwitchVarianceRate = τ := sq_quadraticRingBridgeScale_mul_varianceRate hq'
  obtain ⟨hI, hI₂, hFirst, hSecond⟩ := bridge_centeredEnergy_moments
  change Integrable E Q at hI
  change Integrable (fun f ↦ (E f) ^ 2) Q at hI₂
  have hPow (f : X) : (F f) ^ 2 = (c ^ 2) ^ 2 * (E f) ^ 2 := by simp only [F, mul_pow]
  rw [he]
  have hs : Measurable (fun x : ℝ ↦ x ^ 2) := measurable_id.pow_const 2
  refine ⟨(integrable_map_measure measurable_id.aestronglyMeasurable hF.aemeasurable).mpr (hI.const_mul _),
    (integrable_map_measure hs.aestronglyMeasurable hF.aemeasurable).mpr ?_, ?_, ?_⟩
  · change Integrable (fun f ↦ (F f) ^ 2) Q
    simp_rw [hPow]
    exact hI₂.const_mul _
  · have hId : Measurable (fun x : ℝ ↦ x) := measurable_id
    rw [integral_map hF.aemeasurable hId.aestronglyMeasurable]
    change (∫ f, c ^ 2 * E f ∂Q) = _
    rw [integral_const_mul]
    change (∫ f, E f ∂Q) = _ at hFirst
    rw [hFirst, ← mul_div_assoc, hScale]
  · rw [integral_map hF.aemeasurable hs.aestronglyMeasurable]
    change (∫ f, (F f) ^ 2 ∂Q) = _
    simp_rw [hPow]
    rw [integral_const_mul]
    change (∫ f, (E f) ^ 2 ∂Q) = _ at hSecond
    rw [hSecond, ← mul_assoc, ← mul_pow, hScale]

theorem quadraticRingCenteredBridgeEnergyLaw_variance {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    let μ := (quadraticRingCenteredBridgeEnergyLaw q hq hq' : Measure ℝ)
    let τ := 1 / (2 * (1 - q) / 3)
    variance (fun x ↦ x) μ = τ ^ 2 / 360 := by
  intro μ τ
  obtain ⟨_, hI, hMean, hSecond⟩ := quadraticRingCenteredBridgeEnergyLaw_moments hq hq'
  have hId : Measurable (fun x : ℝ ↦ x) := measurable_id
  have hLp : MemLp (fun x ↦ x) 2 μ := (memLp_two_iff_integrable_sq hId.aestronglyMeasurable).mpr hI
  change (∫ x, x ∂μ) = τ / 12 at hMean
  change (∫ x, x ^ 2 ∂μ) = τ ^ 2 * (7 / 720) at hSecond
  rw [variance_eq_sub hLp]
  change (∫ x, x ^ 2 ∂μ) - (∫ x, x ∂μ) ^ 2 = _
  rw [hMean, hSecond]
  ring

theorem quadraticRingCenteredBridgeEnergyLaw_origin_mean_variance :
    let μ := (quadraticRingCenteredBridgeEnergyLaw 0 le_rfl zero_lt_one : Measure ℝ)
    (∫ x, x ∂μ) = 1 / 8 ∧ variance (fun x ↦ x) μ = 1 / 160 := by
  obtain ⟨_, _, hMean, _⟩ := quadraticRingCenteredBridgeEnergyLaw_moments le_rfl zero_lt_one
  have hVar := quadraticRingCenteredBridgeEnergyLaw_variance le_rfl zero_lt_one
  constructor
  · exact hMean.trans (by norm_num)
  · exact hVar.trans (by norm_num)

end NHBandPoisson

