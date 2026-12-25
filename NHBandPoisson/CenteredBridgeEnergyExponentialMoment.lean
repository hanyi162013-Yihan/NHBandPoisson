module

public import NHBandPoisson.CenteredBridgeEnergyLeadingExponential
public import NHBandPoisson.PoissonSwitchBridgeEnergyExponentialMoment

/-! The centered energy has a finite positive exponential moment
up to its exact upper-tail rate. -/

@[expose] public noncomputable section

open Filter MeasureTheory

open scoped ENNReal

namespace NHBandPoisson

open PlanarPoissonSample

private theorem integrable_exp_mul_independentRealSumWithShiftLaw_self_iff
    (P : ProbabilityMeasure ℝ) (a : ℝ) :
    Integrable (fun x ↦ Real.exp (a*x)) (independentRealSumWithShiftLaw 0 P P : Measure ℝ) ↔
      Integrable (fun x ↦ Real.exp (a*x)) (P : Measure ℝ) := by
  let μ := (P : Measure ℝ)
  let F (x : ℝ) := Real.exp (a*x)
  let G (p : ℝ × ℝ) := 0+p.1+p.2
  let U (x : ℝ) := ENNReal.ofReal (F x)
  have hG : Measurable G := (measurable_fst.const_add _).add measurable_snd
  have hF : Measurable F := Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  have hU : Measurable U := hF.ennreal_ofReal
  have he (p : ℝ × ℝ) : U (G p) = U p.1*U p.2 := by
    unfold U F G
    rw [zero_add,mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  change Integrable F ((μ.prod μ).map G) ↔ Integrable F μ
  rw [← lintegral_ofReal_ne_top_iff_integrable hF.aestronglyMeasurable (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
    ← lintegral_ofReal_ne_top_iff_integrable hF.aestronglyMeasurable (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  change (∫⁻ x, U x ∂(μ.prod μ).map G) ≠ ∞ ↔ (∫⁻ x, U x ∂μ) ≠ ∞
  rw [lintegral_map hU hG]
  simp_rw [he]
  rw [lintegral_prod_mul hU.aemeasurable hU.aemeasurable]
  refine ⟨?_,fun h ↦ ENNReal.mul_ne_top h h⟩
  intro h
  by_contra! hTop
  simp [hTop] at h

private def scaledRawBridgeEnergyForCenteredRing (q : ℝ) : ProbabilityMeasure ℝ :=
  poissonSwitchBridgeEnergyRawLaw.map (fun x ↦ centeredBridgeEnergyComponentScale q*x)

private theorem scaledRawBridgeEnergyForCenteredRing_toMeasure (q : ℝ) :
    (scaledRawBridgeEnergyForCenteredRing q : Measure ℝ) =
      (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
        (fun f ↦ centeredBridgeEnergyComponentScale q*unitIntervalPathEnergy f) := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let c := centeredBridgeEnergyComponentScale q
  let S (x : ℝ) := c*x
  have hS : Measurable S := measurable_id.const_mul _
  change (μ.map unitIntervalPathEnergy).map S = _
  rw [Measure.map_map hS continuous_unitIntervalPathEnergy.measurable]
  rfl

private theorem tailRate_mul_centeredBridgeComponentScale {q : ℝ} (hq : q < 1) :
    quadraticRingCenteredBridgeEnergyTailRate q*centeredBridgeEnergyComponentScale q =
      poissonSwitchBridgeEnergyCriticalExponent := by
  unfold quadraticRingCenteredBridgeEnergyTailRate centeredBridgeEnergyComponentScale
    poissonSwitchBridgeEnergyCriticalExponent
  field_simp [(sub_pos.mpr hq).ne',poissonSwitchVarianceRate_pos.ne']

theorem integrable_exp_mul_quadraticRingCenteredBridgeEnergyLaw_iff {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (a : ℝ) :
    Integrable (fun x ↦ Real.exp (a*x)) (quadraticRingCenteredBridgeEnergyLaw q hq hq' : Measure ℝ) ↔
      a < quadraticRingCenteredBridgeEnergyTailRate q := by
  let P := scaledRawBridgeEnergyForCenteredRing q
  let c := centeredBridgeEnergyComponentScale q
  let F (x : ℝ) := Real.exp (a*x)
  let S (f : C(unitInterval, ℝ)) := c*unitIntervalPathEnergy f
  have hc : 0 < c := by dsimp [c,centeredBridgeEnergyComponentScale]; positivity [sub_pos.mpr hq',poissonSwitchVarianceRate_pos]
  have hF : Measurable F := Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  have hS : Measurable S := continuous_unitIntervalPathEnergy.measurable.const_mul _
  have hLaw : quadraticRingCenteredBridgeEnergyLaw q hq hq' = independentRealSumWithShiftLaw 0 P P :=
    quadraticRingCenteredBridgeEnergyLaw_eq_independentSum hq hq'
  rw [hLaw,integrable_exp_mul_independentRealSumWithShiftLaw_self_iff]
  change Integrable F (scaledRawBridgeEnergyForCenteredRing q : Measure ℝ) ↔ _
  rw [scaledRawBridgeEnergyForCenteredRing_toMeasure,
    integrable_map_measure hF.aestronglyMeasurable hS.aemeasurable]
  have he : F ∘ S = fun f ↦ Real.exp ((a*c)*unitIntervalPathEnergy f) := by
    funext f
    simp only [F,S,Function.comp_apply,mul_assoc]
  rw [he,integrable_exp_mul_poissonSwitchBrownianBridgeEnergy_iff,
    ← tailRate_mul_centeredBridgeComponentScale hq']
  constructor
  · intro h
    by_contra! h'
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right h' hc.le)) h
  · exact fun h ↦ mul_lt_mul_of_pos_right h hc

theorem integral_exp_mul_quadraticRingCenteredBridgeEnergyLaw {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) {a : ℝ} (ha : 0 < a)
    (hRate : a < quadraticRingCenteredBridgeEnergyTailRate q) :
    (∫ x, Real.exp (a*x) ∂(quadraticRingCenteredBridgeEnergyLaw q hq hq' : Measure ℝ)) =
      let v := 1 / (2*(1-q)/3)
      let x := Real.sqrt (a*v/2)
      x/Real.sin x := by
  let c := centeredBridgeEnergyComponentScale q
  let P := scaledRawBridgeEnergyForCenteredRing q
  let S (f : C(unitInterval, ℝ)) := c*unitIntervalPathEnergy f
  let F (x : ℝ) := Real.exp (a*x)
  let x := Real.sqrt (2*(a*c)*poissonSwitchVarianceRate)
  have hc : 0 < c := by dsimp [c,centeredBridgeEnergyComponentScale]; positivity [sub_pos.mpr hq',poissonSwitchVarianceRate_pos]
  have ha' : 0 < a*c := mul_pos ha hc
  have hCrit : a*c < poissonSwitchBridgeEnergyCriticalExponent :=
    (mul_lt_mul_of_pos_right hRate hc).trans_eq (tailRate_mul_centeredBridgeComponentScale hq')
  have hx : 0 < x := Real.sqrt_pos.mpr (by positivity [poissonSwitchVarianceRate_pos])
  have hπ : x < Real.pi := by
    have hs := mul_lt_mul_of_pos_right hCrit (mul_pos (by norm_num : (0:ℝ) < 2) poissonSwitchVarianceRate_pos)
    have he : poissonSwitchBridgeEnergyCriticalExponent*(2*poissonSwitchVarianceRate) = Real.pi^2 := by
      unfold poissonSwitchBridgeEnergyCriticalExponent
      field_simp [poissonSwitchVarianceRate_pos.ne']
    rw [he] at hs
    apply (sq_lt_sq₀ hx.le Real.pi_pos.le).mp
    rw [show x^2 = 2*(a*c)*poissonSwitchVarianceRate from Real.sq_sqrt (by positivity [poissonSwitchVarianceRate_pos])]
    convert hs using 1
    ring
  have hSin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx hπ
  have hF : Measurable F := Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  have hS : Measurable S := continuous_unitIntervalPathEnergy.measurable.const_mul _
  have hI : (∫ y, Real.exp (a*y) ∂(P : Measure ℝ)) = Real.sqrt (x/Real.sin x) := by
    change (∫ y, F y ∂(scaledRawBridgeEnergyForCenteredRing q : Measure ℝ)) = _
    rw [scaledRawBridgeEnergyForCenteredRing_toMeasure,
      integral_map hS.aemeasurable hF.aestronglyMeasurable]
    change (∫ f, Real.exp (a*(c*unitIntervalPathEnergy f))
      ∂(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))) = _
    simp_rw [← mul_assoc a c]
    exact integral_exp_mul_poissonSwitchBrownianBridgeEnergy ha' hCrit
  have hLaw : quadraticRingCenteredBridgeEnergyLaw q hq hq' = independentRealSumWithShiftLaw 0 P P :=
    quadraticRingCenteredBridgeEnergyLaw_eq_independentSum hq hq'
  rw [hLaw]
  have hSum := integral_exp_neg_mul_independentRealSumWithShiftLaw 0 (-a) P P
  simp only [neg_neg,mul_zero,Real.exp_zero,one_mul,hI,← pow_two,
    Real.sq_sqrt (div_nonneg hx.le hSin.le)] at hSum
  rw [hSum]
  have he : 2*(a*c)*poissonSwitchVarianceRate = a*(1/(2*(1-q)/3))/2 := by
    unfold c centeredBridgeEnergyComponentScale
    field_simp [(sub_pos.mpr hq').ne',poissonSwitchVarianceRate_pos.ne']
    norm_num
  dsimp only [x]
  rw [he]

theorem integrable_pow_quadraticRingCenteredBridgeEnergyLaw {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (p : ℕ) :
    Integrable (fun x ↦ x^p) (quadraticRingCenteredBridgeEnergyLaw q hq hq' : Measure ℝ) := by
  let μ := (quadraticRingCenteredBridgeEnergyLaw q hq hq' : Measure ℝ)
  let a := quadraticRingCenteredBridgeEnergyTailRate q/2
  have hβ := quadraticRingCenteredBridgeEnergyTailRate_pos hq'
  have ha : 0 < a := div_pos hβ (by norm_num)
  have hI : Integrable (fun x ↦ Real.exp (a*x)) μ :=
    (integrable_exp_mul_quadraticRingCenteredBridgeEnergyLaw_iff hq hq' a).mpr (by dsimp [a]; linarith)
  refine (hI.const_mul ((p.factorial:ℝ)/(a^p))).mono'
    (measurable_id.pow_const p).aestronglyMeasurable ?_
  filter_upwards [ae_quadraticRingCenteredBridgeEnergyLaw_nonneg hq hq'] with x hx
  rw [Real.norm_of_nonneg (pow_nonneg hx _)]
  have hf : 0 < (p.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (a*x) (mul_nonneg ha.le hx) p)
  rw [mul_pow] at h
  change x^p ≤ ((p.factorial:ℝ)/(a^p))*Real.exp (a*x)
  rw [show ((p.factorial:ℝ)/(a^p))*Real.exp (a*x) =
    Real.exp (a*x)*(p.factorial:ℝ)/(a^p) by ring]
  exact (le_div_iff₀ (pow_pos ha p)).mpr (by simpa only [mul_comm (x^p)] using h)

end NHBandPoisson
