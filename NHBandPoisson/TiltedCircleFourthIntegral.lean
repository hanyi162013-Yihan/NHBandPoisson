module

public import NHBandPoisson.TiltedCirclePrefixMultiplier
public import NHBandPoisson.DiagonalDensity
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Lemma 8.1 as a nonnegative integral with the unnormalized product
of the independent circle tilts. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def phaseCircleTiltWeight (ξ : Fin n → ℂ) (θ : Fin n → PhaseAngleCircle) : ℝ≥0∞ :=
  ∏ e, ENNReal.ofReal (Real.exp (ξ e*phaseOnAngle (θ e)).re)

theorem measurable_phaseCircleTiltWeight (ξ : Fin n → ℂ) :
    Measurable (phaseCircleTiltWeight ξ) := by
  apply Finset.measurable_fun_prod
  intro e _
  exact ((Real.continuous_exp.comp (Complex.continuous_re.comp
    (continuous_const.mul (continuous_phaseOnAngle.comp (continuous_apply e))))).measurable).ennreal_ofReal

noncomputable def phaseCircleTiltNormalizer (ξ : Fin n → ℂ) : ℝ≥0∞ :=
  ∏ e, ENNReal.ofReal (phaseAngleNormalizer ‖ξ e‖)

theorem lintegral_phaseCircleTiltWeight_eq (ξ : Fin n → ℂ) {f : (Fin n → PhaseAngleCircle) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ θ, phaseCircleTiltWeight ξ θ*f θ)=
      phaseCircleTiltNormalizer ξ*(∫⁻ θ, f θ ∂tiltedCirclePhaseProductLaw ξ) := by
  let d (e : Fin n) (t : PhaseAngleCircle) :=
    ENNReal.ofReal (Real.exp (ξ e*phaseOnAngle t).re/phaseAngleNormalizer ‖ξ e‖)
  let q (θ : Fin n → PhaseAngleCircle) := ∏ e, d e (θ e)
  have hd (e : Fin n) : Measurable (d e) :=
    ((Real.continuous_exp.comp (Complex.continuous_re.comp
      (continuous_const.mul continuous_phaseOnAngle))).div_const _).measurable.ennreal_ofReal
  have hq : Measurable q := Finset.measurable_fun_prod _ (fun e _ ↦ (hd e).comp (measurable_pi_apply e))
  have hp : tiltedCirclePhaseProductLaw ξ=volume.withDensity q := by
    apply pi_eq_withDensity_prod_of_sigmaFinite d hd
    intro e
    change SigmaFinite (tiltedCirclePhaseLaw (ξ e))
    infer_instance
  have hPt (θ : Fin n → PhaseAngleCircle) :
      phaseCircleTiltWeight ξ θ=phaseCircleTiltNormalizer ξ*q θ := by
    unfold phaseCircleTiltWeight phaseCircleTiltNormalizer q
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    have hZ := phaseAngleNormalizer_pos ‖ξ e‖
    unfold d
    rw [← ENNReal.ofReal_mul hZ.le]
    congr 1
    field_simp [hZ.ne']
  simp only [hp,lintegral_withDensity_eq_lintegral_mul _ hq hf,Pi.mul_apply,hPt,mul_assoc]
  exact lintegral_const_mul _ (hq.mul hf)

theorem lintegral_phaseCirclePrefix_fourth_le (d : ℕ) (ξ : Fin n → ℂ)
    (v₀ : ℂ) (v : Fin n → ℂ) {I : Type*} [Fintype I]
    (c : I → ℂ) (k : I → Fin n → ℤ) (b : Fin n → ℤ)
    (hb : ∀ r e, b e≤k r e ∧ k r e≤b e+d) :
    let Q := phaseCircleLaurentPolynomial c k
    let U := phaseCirclePrefixMultiplier v₀ v
    let S := phaseMultiplierWeightedSquare (2*d+5) (fun e ↦ ‖ξ e‖) v₀ v
    let K := (phaseMultiplierConstant (d+2)*phaseMultiplierConstant (d+1))^2
    (∫⁻ θ, phaseCircleTiltWeight ξ θ*ENNReal.ofReal (‖U θ‖^4*‖Q θ‖^2))≤
      ENNReal.ofReal (K*S^2)*(∫⁻ θ, phaseCircleTiltWeight ξ θ*ENNReal.ofReal (‖Q θ‖^2)) := by
  intro Q U S K
  let μ := tiltedCirclePhaseProductLaw ξ
  let f (θ : Fin n → PhaseAngleCircle) := ‖U θ‖^4*‖Q θ‖^2
  let g (θ : Fin n → PhaseAngleCircle) := ‖Q θ‖^2
  have hQ : Continuous Q := continuous_phaseCircleLaurentPolynomial c k
  have hU : Continuous U := continuous_phaseCirclePrefixMultiplier v₀ v
  have hf : Continuous f := (hU.norm.pow 4).mul (hQ.norm.pow 2)
  have hg : Continuous g := hQ.norm.pow 2
  letI : IsProbabilityMeasure μ := by unfold μ tiltedCirclePhaseProductLaw; infer_instance
  have hIntf : Integrable f μ := hf.integrable_of_hasCompactSupport (.of_compactSpace f)
  have hIntg : Integrable g μ := hg.integrable_of_hasCompactSupport (.of_compactSpace g)
  have hf₀ (θ) : 0≤f θ := by dsimp [f]; positivity
  have hg₀ (θ) : 0≤g θ := sq_nonneg _
  have hL2 := phaseCircleL2Norm_prefixMultiplier_fourth d ξ v₀ v c k b hb
  have hNorm (θ : Fin n → PhaseAngleCircle) : ‖(U θ)^2*Q θ‖^2=f θ := by
    rw [norm_mul,norm_pow,mul_pow,← pow_mul]
  change phaseCircleL2Norm ξ (fun θ ↦ (U θ)^2*Q θ)≤_ at hL2
  simp only [phaseCircleL2Norm,hNorm] at hL2
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hL2 2
  change (Real.sqrt (∫ θ, f θ ∂μ))^2≤
    (phaseMultiplierConstant (d+2)*phaseMultiplierConstant (d+1)*S*
      Real.sqrt (∫ θ, g θ ∂μ))^2 at hh
  rw [Real.sq_sqrt (integral_nonneg hf₀),mul_pow,mul_pow,Real.sq_sqrt (integral_nonneg hg₀)] at hh
  have hLin := ENNReal.ofReal_le_ofReal hh
  change ENNReal.ofReal (∫ θ, f θ ∂μ)≤ENNReal.ofReal (K*S^2*(∫ θ, g θ ∂μ)) at hLin
  rw [ENNReal.ofReal_mul (show 0≤K*S^2 by dsimp [K]; positivity),
    ofReal_integral_eq_lintegral_ofReal hIntf (ae_of_all _ hf₀),
    ofReal_integral_eq_lintegral_ofReal hIntg (ae_of_all _ hg₀)] at hLin
  rw [lintegral_phaseCircleTiltWeight_eq ξ hf.measurable.ennreal_ofReal,
    lintegral_phaseCircleTiltWeight_eq ξ hg.measurable.ennreal_ofReal]
  exact (mul_le_mul_of_nonneg_left hLin zero_le).trans_eq (by ring)

end NHBandPoisson
