module

public import NHBandPoisson.PhaseAngleLaw

/-! Dilation on bounded-degree polynomials in one tilted phase. -/

@[expose] public section

open MeasureTheory Set

namespace NHBandPoisson

private theorem sq_setIntegral_le_length_mul_integral_sq (f : ℝ → ℝ) (hf : Continuous f)
    {u v : ℝ} (huv : u<v) :
    (∫ x in Icc u v, f x)^2≤(v-u)*(∫ x in Icc u v, (f x)^2) := by
  let μ := (volume : Measure ℝ).restrict (Icc u v)
  let s := ∫ x, f x ∂μ
  let b := s/(v-u)
  have hLen : μ.real univ=v-u := by
    rw [Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr huv.le)]
  have hf₁ : Integrable f μ := hf.continuousOn.integrableOn_compact isCompact_Icc
  have hf₂ : Integrable (fun x ↦ (f x)^2) μ := (hf.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hNonneg : 0≤∫ x, (f x-b)^2 ∂μ := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hExpand : (∫ x, (f x-b)^2 ∂μ)=(∫ x, (f x)^2 ∂μ)-2*b*s+(v-u)*b^2 := by
    have hEq : (fun x ↦ (f x-b)^2) =
        fun x ↦ ((f x)^2-(2*b)*f x)+b^2 := by
      funext x
      ring
    rw [hEq]
    have hAdd :
        (∫ x, ((f x)^2-(2*b)*f x)+b^2 ∂μ)=
          (∫ x, (f x)^2-(2*b)*f x ∂μ)+(∫ _ : ℝ, b^2 ∂μ) :=
      integral_add (hf₂.sub (hf₁.const_mul (2*b))) (integrable_const (b^2))
    have hSub :
        (∫ x, (f x)^2-(2*b)*f x ∂μ)=(∫ x, (f x)^2 ∂μ)-(∫ x, (2*b)*f x ∂μ) :=
      integral_sub hf₂ (hf₁.const_mul (2*b))
    rw [hAdd,hSub,integral_const_mul,integral_const,hLen,smul_eq_mul]
  rw [hExpand] at hNonneg
  have h := mul_nonneg (sub_pos.mpr huv).le hNonneg
  have hs : (v-u)*b=s := by
    dsimp [b]
    field_simp [(sub_pos.mpr huv).ne']
  calc
    s^2 = 2*b*s*(v-u)-(v-u)*b^2*(v-u) := by
      rw [← hs]
      ring
    _ ≤ (v-u)*(∫ x, (f x)^2 ∂μ) := by nlinarith only [h]

theorem phaseInterpolationArc_integral_le {a : ℝ} (ha : 0≤a)
    (f : ℝ → ℝ) (hf : Continuous f) (hF : ∀ x, 0≤f x) :
    (∫ x in phaseInterpolationArc a, f x)≤
      (2*Real.pi*Real.exp 1)*(∫ x, f x ∂phaseAngleLaw a) := by
  let J := Icc (-Real.pi) Real.pi
  let I := phaseInterpolationArc a
  let c := 2*Real.pi*Real.exp 1
  let w (x : ℝ) := phaseAngleWeight a x/phaseAngleNormalizer a
  have hc : 0<c := by dsimp [c]; positivity
  have hw : Continuous w := (continuous_phaseAngleWeight a).div_const _
  have hw₀ (x : ℝ) : 0≤w x :=
    div_nonneg (Real.exp_pos _).le (phaseAngleNormalizer_pos a).le
  have hwF : Continuous (fun x ↦ c*w x*f x) :=
    (continuous_const.mul hw).mul hf
  have hwFI : IntegrableOn (fun x ↦ c*w x*f x) I volume :=
    hwF.continuousOn.integrableOn_compact isCompact_Icc
  have hwFJ : IntegrableOn (fun x ↦ c*w x*f x) J volume :=
    hwF.continuousOn.integrableOn_compact isCompact_Icc
  have hM : (∫ x, f x ∂phaseAngleLaw a)=∫ x in J, w x*f x := by
    change (∫ x, f x ∂((volume : Measure ℝ).restrict J).withDensity (fun x ↦ ENNReal.ofReal (w x)))=_
    rw [integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
    simp_rw [ENNReal.toReal_ofReal (hw₀ _),smul_eq_mul]
  rw [hM,← integral_const_mul]
  calc
    _ ≤ ∫ x in I, c*w x*f x := by
      apply setIntegral_mono_on
        (hf.continuousOn.integrableOn_compact isCompact_Icc)
        hwFI measurableSet_Icc
      intro x hx
      have h := (mul_le_mul_of_nonneg_left (phaseAngleDensity_lower_on_arc ha hx) hc.le)
      change c*c⁻¹≤c*w x at h
      rw [mul_inv_cancel₀ hc.ne'] at h
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h (hF x)
    _ ≤ _ := by
      change (∫ x in I, c*w x*f x)≤∫ x in J, c*(w x*f x)
      simpa only [mul_assoc] using setIntegral_mono_set
        hwFJ
        (ae_of_all _ (fun x ↦ mul_nonneg (mul_nonneg hc.le (hw₀ x)) (hF x)))
        (Filter.Eventually.of_forall (phaseInterpolationArc_subset ha))

noncomputable def phaseInterpolationConstant (D : ℕ) : ℝ :=
  (8*((D:ℝ)+1)/(2/Real.pi))^D*(2*((D:ℝ)+1)^2)

theorem sq_norm_vectorPolynomialEval_le_phaseAngleLaw
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : ℕ} (p : Fin (D+1) → E) {a : ℝ} (ha : 0≤a)
    (z : ℂ) (hz : ‖z‖≤2) :
    ‖vectorPolynomialEval p z‖^2 ≤
      ((phaseInterpolationConstant D)^2*(2*Real.pi*Real.exp 1))*(1+a)^(2*D+1)*
        ∫ x, ‖vectorPolynomialEval p (phaseAtAngle x)‖^2 ∂phaseAngleLaw a := by
  let h := phaseAngleWidth a
  let C := phaseInterpolationConstant D
  let I := phaseInterpolationArc a
  let f (x : ℝ) := ‖vectorPolynomialEval p (phaseAtAngle x)‖
  have hh : 0<h := phaseAngleWidth_pos ha
  have hC : 0≤C := by dsimp [C,phaseInterpolationConstant]; positivity
  have hf : Continuous f := ((continuous_vectorPolynomialEval p).comp continuous_phaseAtAngle).norm
  have hLen : h/2-(-h/2)=h := by ring
  have hInt := norm_vectorPolynomialEval_le_integral_phaseArc p
    (show -h/2<h/2 by linarith) (show h/2-(-h/2)≤1 by rw [hLen]; exact phaseAngleWidth_le_one ha)
    z hz
  change ‖vectorPolynomialEval p z‖≤C/(h/2-(-h/2))^(D+1)*(∫ x in I, f x) at hInt
  rw [hLen] at hInt
  have hCS := sq_setIntegral_le_length_mul_integral_sq f hf (show -h/2<h/2 by linarith)
  change (∫ x in I, f x)^2≤(h/2-(-h/2))*(∫ x in I, (f x)^2) at hCS
  rw [hLen] at hCS
  have hPow : (C/h^(D+1))^2*h=C^2*(1+a)^(2*D+1) := by
    dsimp [h,phaseAngleWidth]
    rw [inv_pow,div_inv_eq_mul,mul_pow,← pow_mul]
    rw [show (D+1)*2=2*D+1+1 by omega]
    rw [pow_succ (1+a) (2*D+1),mul_assoc (C^2),
      mul_inv_cancel_right₀ (show 1+a≠0 by linarith)]
  calc
    _ ≤ (C/h^(D+1))^2*(∫ x in I, f x)^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hInt _
    _ ≤ (C/h^(D+1))^2*(h*(∫ x in I, (f x)^2)) :=
      mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
    _ = C^2*(1+a)^(2*D+1)*(∫ x in I, (f x)^2) := by rw [← mul_assoc,hPow]
    _ ≤ (C^2*(1+a)^(2*D+1))*
        ((2*Real.pi*Real.exp 1)*∫ x, (f x)^2 ∂phaseAngleLaw a) :=
      mul_le_mul_of_nonneg_left
        (phaseInterpolationArc_integral_le ha (fun x ↦ (f x)^2) (hf.pow 2) (fun _ ↦ sq_nonneg _))
        (by positivity)
    _ = _ := by change _ = (C^2*(2*Real.pi*Real.exp 1))*(1+a)^(2*D+1)*_
                ring

end NHBandPoisson
