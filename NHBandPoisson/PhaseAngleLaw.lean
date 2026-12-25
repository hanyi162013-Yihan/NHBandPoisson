module

public import NHBandPoisson.PhaseArcInterpolation
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The tilted phase distribution in coordinates centered at its maximum,
with a lower density bound on the short interpolation arc. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

noncomputable def phaseAngleWeight (a x : ℝ) : ℝ :=
  Real.exp (a*Real.cos x)

noncomputable def phaseAngleNormalizer (a : ℝ) : ℝ :=
  ∫ x in Icc (-Real.pi) Real.pi, phaseAngleWeight a x

noncomputable def phaseAngleLaw (a : ℝ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi)).withDensity
    (fun x ↦ ENNReal.ofReal (phaseAngleWeight a x/phaseAngleNormalizer a))

theorem continuous_phaseAngleWeight (a : ℝ) : Continuous (phaseAngleWeight a) :=
  Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)

private theorem volumeReal_phaseAngleInterval :
    (volume : Measure ℝ).real (Icc (-Real.pi) Real.pi)=2*Real.pi := by
  rw [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

theorem phaseAngleNormalizer_pos (a : ℝ) : 0<phaseAngleNormalizer a := by
  have hInt : IntegrableOn (phaseAngleWeight a) (Icc (-Real.pi) Real.pi) volume :=
    (continuous_phaseAngleWeight a).continuousOn.integrableOn_compact isCompact_Icc
  have hLow : (2*Real.pi)*Real.exp (-|a|)≤phaseAngleNormalizer a := by
    rw [phaseAngleNormalizer,← volumeReal_phaseAngleInterval,← smul_eq_mul,← setIntegral_const]
    apply setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc])) hInt measurableSet_Icc
    intro x _
    apply Real.exp_le_exp.mpr
    have hcos : |Real.cos x|≤1 := abs_le.2 ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    have hAbs : |a*Real.cos x|≤|a| := by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hcos (abs_nonneg a)
    exact (neg_le_neg hAbs).trans (neg_abs_le _)
  exact lt_of_lt_of_le (by positivity) hLow

theorem phaseAngleNormalizer_le {a : ℝ} (ha : 0≤a) :
    phaseAngleNormalizer a≤(2*Real.pi)*Real.exp a := by
  rw [phaseAngleNormalizer,← volumeReal_phaseAngleInterval,← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on
    ((continuous_phaseAngleWeight a).continuousOn.integrableOn_compact isCompact_Icc)
    (integrableOn_const (by simp [Real.volume_Icc])) measurableSet_Icc
  intro x _
  exact Real.exp_le_exp.mpr (mul_le_of_le_one_right ha (Real.cos_le_one _))

theorem isProbabilityMeasure_phaseAngleLaw (a : ℝ) :
    IsProbabilityMeasure (phaseAngleLaw a) := by
  have hZ := phaseAngleNormalizer_pos a
  let μ := (volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi)
  have hInt : Integrable (fun x ↦ phaseAngleWeight a x/phaseAngleNormalizer a) μ :=
    ((continuous_phaseAngleWeight a).div_const _).continuousOn.integrableOn_compact isCompact_Icc
  constructor
  rw [phaseAngleLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hInt
      (ae_of_all _ (fun x ↦ div_nonneg (Real.exp_pos _).le hZ.le)),
    integral_div]
  change ENNReal.ofReal (phaseAngleNormalizer a/phaseAngleNormalizer a)=_
  simp [hZ.ne']

noncomputable def phaseAngleWidth (a : ℝ) : ℝ := (1+a)⁻¹

noncomputable def phaseInterpolationArc (a : ℝ) : Set ℝ :=
  Icc (-(phaseAngleWidth a)/2) ((phaseAngleWidth a)/2)

theorem phaseAngleWidth_pos {a : ℝ} (ha : 0≤a) : 0<phaseAngleWidth a := by
  unfold phaseAngleWidth
  positivity

theorem phaseAngleWidth_le_one {a : ℝ} (ha : 0≤a) : phaseAngleWidth a≤1 := by
  unfold phaseAngleWidth
  exact inv_le_one_of_one_le₀ (by linarith)

theorem phaseInterpolationArc_subset {a : ℝ} (ha : 0≤a) :
    phaseInterpolationArc a ⊆ Icc (-Real.pi) Real.pi := by
  apply Icc_subset_Icc
  · linarith [phaseAngleWidth_le_one ha,Real.two_le_pi]
  · linarith [phaseAngleWidth_le_one ha,Real.two_le_pi]

theorem phaseAngleDensity_lower_on_arc {a x : ℝ} (ha : 0≤a) (hx : x∈phaseInterpolationArc a) :
    (2*Real.pi*Real.exp 1)⁻¹≤phaseAngleWeight a x/phaseAngleNormalizer a := by
  have hW := phaseAngleWidth_le_one ha
  have hW' := phaseAngleWidth_pos ha
  have hAbs : |x|≤phaseAngleWidth a/2 := abs_le.mpr (by
    obtain ⟨hx₁,hx₂⟩ := hx
    exact ⟨by linarith,hx₂⟩)
  have hSq : x^2/2≤phaseAngleWidth a := by
    have h := pow_le_pow_left₀ (abs_nonneg x) hAbs 2
    rw [sq_abs] at h
    nlinarith [mul_le_mul_of_nonneg_right hW hW'.le]
  have hCost : a*(x^2/2)≤1 := by
    refine (mul_le_mul_of_nonneg_left hSq ha).trans ?_
    unfold phaseAngleWidth
    rw [← div_eq_mul_inv]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hExp : Real.exp (a-1)≤phaseAngleWeight a x := by
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := x)) ha]
  calc
    _ = Real.exp (a-1)/((2*Real.pi)*Real.exp a) := by
      rw [Real.exp_sub,inv_eq_one_div]
      field_simp
    _ ≤ phaseAngleWeight a x/((2*Real.pi)*Real.exp a) :=
      div_le_div_of_nonneg_right hExp (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_pos _).le (phaseAngleNormalizer_pos a)
      (phaseAngleNormalizer_le ha)

end NHBandPoisson
