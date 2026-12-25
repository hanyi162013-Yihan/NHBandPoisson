module

public import NHBandPoisson.CenteredBridgeEnergySmallTail
public import NHBandPoisson.NonnegativeLaplaceUniqueness
public import NHBandPoisson.PoissonSwitchBridgeEnergyAtomless

/-! The centered bridge energy is a sum of two independently scaled
raw bridge energies, and consequently has no atoms. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

open PlanarPoissonSample

theorem quadraticRingCenteredBridgeEnergyLaw_eq_independentSum
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    let v := 1 / (2 * (1-q) / 3)
    let P := poissonSwitchBridgeEnergyRawLaw.map (fun x ↦ (v/(4*poissonSwitchVarianceRate))*x)
    quadraticRingCenteredBridgeEnergyLaw q hq hq' = independentRealSumWithShiftLaw 0 P P := by
  intro v P
  let c := v/(4*poissonSwitchVarianceRate)
  let S (x : ℝ) := c*x
  have hc : 0 ≤ c := by
    dsimp [c,v]
    positivity [poissonSwitchVarianceRate_pos,sub_pos.mpr hq']
  have hS : Measurable S := measurable_id.const_mul c
  have hP : ∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x := by
    change ∀ᵐ x ∂(poissonSwitchBridgeEnergyRawLaw : Measure ℝ).map S, 0 ≤ x
    apply (ae_map_iff hS.aemeasurable measurableSet_Ici).mpr
    exact ae_poissonSwitchBridgeEnergyRawLaw_nonneg.mono fun x hx ↦ mul_nonneg hc hx
  apply ProbabilityMeasure.toMeasure_injective
  apply measure_eq_of_nonnegative_laplace
    (ae_quadraticRingCenteredBridgeEnergyLaw_nonneg hq hq')
    (ae_independentRealSumWithShiftLaw_nonneg le_rfl hP hP)
  intro a ha
  rw [integral_exp_neg_mul_independentRealSumWithShiftLaw, mul_zero,Real.exp_zero,one_mul]
  have hL : (∫ x, Real.exp (-a*x) ∂(P : Measure ℝ)) =
      realProbabilityLaplace poissonSwitchBridgeEnergyRawLaw (a*c) := by
    let E (x : ℝ) := Real.exp (-a*x)
    have hE : Measurable E := Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
    change (∫ x, E x ∂(poissonSwitchBridgeEnergyRawLaw : Measure ℝ).map S) = _
    rw [integral_map hS.aemeasurable hE.aestronglyMeasurable]
    unfold realProbabilityLaplace
    apply integral_congr_ae
    filter_upwards with x
    change Real.exp (-a*(c*x)) = Real.exp (-(a*c)*x)
    apply congrArg Real.exp
    ring
  rw [hL,← pow_two]
  exact realProbabilityLaplace_quadraticRingCenteredBridgeEnergyLaw_eq_sq hq hq' ha

theorem measure_quadraticRingCenteredBridgeEnergyLaw_singleton
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (a : ℝ) :
    (quadraticRingCenteredBridgeEnergyLaw q hq hq' : Measure ℝ) {a} = 0 := by
  let v := 1 / (2 * (1-q) / 3)
  let c := v/(4*poissonSwitchVarianceRate)
  let S (x : ℝ) := c*x
  let P := poissonSwitchBridgeEnergyRawLaw.map S
  have hc : 0 < c := by
    dsimp [c,v]
    positivity [poissonSwitchVarianceRate_pos,sub_pos.mpr hq']
  have hS : Measurable S := measurable_id.const_mul c
  have hP (x : ℝ) : (P : Measure ℝ) {x} = 0 := by
    change ((poissonSwitchBridgeEnergyRawLaw : Measure ℝ).map S) {x} = 0
    rw [Measure.map_apply hS (measurableSet_singleton x)]
    have he : S ⁻¹' {x} = {x/c} := by
      ext y
      change c*y = x ↔ y = x/c
      rw [eq_div_iff hc.ne',mul_comm c]
    rw [he]
    exact measure_poissonSwitchBrownianBridgeEnergy_singleton _
  rw [quadraticRingCenteredBridgeEnergyLaw_eq_independentSum hq hq']
  let F (p : ℝ × ℝ) := 0+p.1+p.2
  have hF : Measurable F := (measurable_fst.const_add _).add measurable_snd
  change (((P : Measure ℝ).prod (P : Measure ℝ)).map F) {a} = 0
  have hAt (s : ℝ) : (fun t ↦ (s,t)) ⁻¹' (F ⁻¹' {a}) = {a-s} := by
    ext t
    change 0+s+t = a ↔ t = a-s
    constructor <;> intro h <;> linarith
  rw [Measure.map_apply hF (measurableSet_singleton a),
    Measure.prod_apply (hF (measurableSet_singleton a))]
  simp_rw [hAt,hP,lintegral_zero]

end NHBandPoisson
