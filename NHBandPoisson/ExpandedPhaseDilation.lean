module

public import NHBandPoisson.ExpandedPhaseArc
public import NHBandPoisson.PhaseDilationCross

/-! The one-coordinate dilation on the tilted polynomial subspace
has squared norm bounded by a constant times (1+a)^D. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson.ExpandedPhase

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

theorem arc_integral_le {a : ℝ} (ha : 0≤a)
    (f : ℝ → ℝ) (hf : Continuous f) (hF : ∀ x, 0≤f x) :
    (∫ x in arc a, f x)≤
      (massConstant*width a)*(∫ x, f x ∂phaseAngleLaw a) := by
  let J := Icc (-Real.pi) Real.pi
  let I := arc a
  let c := massConstant*width a
  let w (x : ℝ) := phaseAngleWeight a x/phaseAngleNormalizer a
  have hc : 0<c := mul_pos (by unfold massConstant; positivity) (width_pos ha)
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
      have h : 1 ≤ c*w x := density_lower ha hx
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h (hF x)
    _ ≤ _ := by
      change (∫ x in I, c*w x*f x)≤∫ x in J, c*(w x*f x)
      simpa only [mul_assoc] using setIntegral_mono_set
        hwFJ
        (ae_of_all _ (fun x ↦ mul_nonneg (mul_nonneg hc.le (hw₀ x)) (hF x)))
        (Filter.Eventually.of_forall (arc_subset ha))


def dilationBound (D : ℕ) (a : ℝ) :=
  phaseInterpolationConstant D ^ 2 * massConstant * (1+a)^D

theorem dilationBound_nonneg (D : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ dilationBound D a := by
  unfold dilationBound massConstant
  positivity

theorem sq_eval_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : ℕ} (p : Fin (D+1) → E) {a : ℝ} (ha : 0≤a)
    (z : ℂ) (hz : ‖z‖≤2) :
    ‖vectorPolynomialEval p z‖^2 ≤
      dilationBound D a *
        ∫ x, ‖vectorPolynomialEval p (phaseAtAngle x)‖^2 ∂phaseAngleLaw a := by
  let h := width a
  let C := phaseInterpolationConstant D
  let I := arc a
  let f (x : ℝ) := ‖vectorPolynomialEval p (phaseAtAngle x)‖
  have hh : 0<h := width_pos ha
  have hf : Continuous f := ((continuous_vectorPolynomialEval p).comp continuous_phaseAtAngle).norm
  have hLen : h/2-(-h/2)=h := by ring
  have hInt := norm_vectorPolynomialEval_le_integral_phaseArc p
    (show -h/2<h/2 by linarith) (show h/2-(-h/2)≤1 by rw [hLen]; exact width_le_one ha)
    z hz
  change ‖vectorPolynomialEval p z‖≤C/(h/2-(-h/2))^(D+1)*(∫ x in I, f x) at hInt
  rw [hLen] at hInt
  have hCS := sq_setIntegral_le_length_mul_integral_sq f hf (show -h/2<h/2 by linarith)
  change (∫ x in I, f x)^2≤(h/2-(-h/2))*(∫ x in I, (f x)^2) at hCS
  rw [hLen] at hCS
  have hPow : (C/h^(D+1))^2*h*(massConstant*h) = dilationBound D a := by
    have hsq : (h^D)^2 = ((1+a)^D)⁻¹ := by
      unfold h width
      rw [← pow_mul,mul_comm D, pow_mul,inv_pow,Real.sq_sqrt (by positivity),inv_pow]
    have hne : (1+a)^D ≠ 0 := by positivity
    rw [pow_succ h D,div_pow,mul_pow,hsq,dilationBound]
    change C^2 / (((1+a)^D)⁻¹ * h^2) * h * (massConstant*h) = C^2 * massConstant * (1+a)^D
    field_simp
  calc
    _ ≤ (C/h^(D+1))^2*(∫ x in I, f x)^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hInt _
    _ ≤ (C/h^(D+1))^2*(h*(∫ x in I, (f x)^2)) :=
      mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
    _ ≤ (C/h^(D+1))^2*(h*((massConstant*h)*∫ x, (f x)^2 ∂phaseAngleLaw a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (arc_integral_le ha (fun x ↦ (f x)^2) (hf.pow 2) (fun _ ↦ sq_nonneg _)) hh.le) (sq_nonneg _)
    _ = _ := by rw [← mul_assoc,← mul_assoc,hPow]

theorem sq_norm_phaseDilationPolynomial_le (D : ℕ) {a : ℝ} (ha : 0≤a)
    {t : ℂ} (ht : ‖t‖≤2) (p : Fin (D+1) → ℂ) :
    ‖phasePolynomialToLp D a (phaseDilationCoefficients D t p)‖^2≤
      dilationBound D a*‖phasePolynomialToLp D a p‖^2 := by
  let C := dilationBound D a*‖phasePolynomialToLp D a p‖^2
  have := isProbabilityMeasure_phaseAngleLaw a
  have hEval (x : ℝ) :
      ‖phasePolynomialFun (phaseDilationCoefficients D t p) x‖^2≤C := by
    unfold phasePolynomialFun
    rw [vectorPolynomialEval_phaseDilationCoefficients]
    have hz : ‖t*phaseAtAngle x‖≤2 := by rw [norm_mul,norm_phaseAtAngle,mul_one]; exact ht
    have h := sq_eval_le p ha _ hz
    change ‖vectorPolynomialEval p (t*phaseAtAngle x)‖^2≤
      dilationBound D a*(∫ y, ‖phasePolynomialFun p y‖^2 ∂phaseAngleLaw a) at h
    rwa [← sq_norm_phasePolynomialToLp D a p] at h
  rw [sq_norm_phasePolynomialToLp]
  refine (integral_mono_of_nonneg (ae_of_all _ (fun x ↦ sq_nonneg _))
    (integrable_const C) (ae_of_all _ hEval)).trans_eq ?_
  simp only [integral_const,probReal_univ,one_smul,C]

theorem norm_phaseDilationOperator_le (D : ℕ) {a : ℝ} (ha : 0≤a) {t : ℂ} (ht : ‖t‖≤2) :
    ‖phaseDilationOperator D ha t‖≤Real.sqrt (dilationBound D a) := by
  let C := dilationBound D a
  let Q := phasePolynomialEquiv D ha
  have hC : 0≤C := dilationBound_nonneg D ha
  have hRange : ‖phaseDilationOnRange D ha t‖≤Real.sqrt C := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    obtain ⟨p,rfl⟩ := Q.surjective x
    change ‖phasePolynomialToLp D a (phaseDilationCoefficients D t (Q.symm (Q p)))‖≤
      Real.sqrt C*‖phasePolynomialToLp D a p‖
    rw [LinearEquiv.symm_apply_apply]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hC]
    exact sq_norm_phaseDilationPolynomial_le D ha ht p
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hRange (Submodule.orthogonalProjectionOnto_norm_le _)
      (norm_nonneg ((phasePolynomialRange D a).orthogonalProjectionOnto))
      (Real.sqrt_nonneg _)).trans_eq (mul_one _))

theorem norm_phaseDilationWithPhase_le (D : ℕ) {a : ℝ} (ha : 0≤a) {t : ℂ} (ht : ‖t‖≤2) :
    ‖phaseDilationWithPhase D ha t‖≤Real.sqrt (dilationBound D a) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  rw [phaseDilationWithPhase_apply,LinearIsometryEquiv.norm_map]
  exact ((phaseDilationOperator D ha t).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (norm_phaseDilationOperator_le D ha ht) (norm_nonneg x))

end NHBandPoisson.ExpandedPhase
