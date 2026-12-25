module

public import NHBandPoisson.PhasePolynomialDilation
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Lemma 8.1, Step 2. The tilted phase concentrates on an arc of
length (1+a)⁻¹ᐟ². Bounding the normalizer at this scale cancels the
length of the integration arc in the interpolation estimate. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson.ExpandedPhase

def width (a : ℝ) := (Real.sqrt (1+a))⁻¹

def arc (a : ℝ) := Icc (-width a/2) (width a/2)

def massConstant := Real.exp 2 * Real.sqrt (Real.pi^3)

theorem width_pos {a : ℝ} (ha : 0 ≤ a) : 0 < width a := by
  unfold width
  positivity

theorem width_le_one {a : ℝ} (ha : 0 ≤ a) : width a ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))

theorem arc_subset {a : ℝ} (ha : 0 ≤ a) : arc a ⊆ Icc (-Real.pi) Real.pi := by
  apply Icc_subset_Icc <;> linarith [width_le_one ha,Real.two_le_pi]

/-- Compare on the whole angle interval with an integrable Gaussian
whose quadratic coefficient stays positive even at zero tilt. -/
theorem normalizer_le {a : ℝ} (ha : 0 ≤ a) :
    phaseAngleNormalizer a ≤ Real.exp (a+1) * (Real.sqrt (Real.pi^3) * width a) := by
  let q := (1+a)/Real.pi^2
  have hq : 0 < q := by unfold q; positivity
  have hweight (x : ℝ) (hx : x ∈ Icc (-Real.pi) Real.pi) :
      phaseAngleWeight a x ≤ Real.exp (a+1) * Real.exp (-q*x^2) := by
    rw [phaseAngleWeight,← Real.exp_add,Real.exp_le_exp]
    have hx' := abs_le.mpr hx
    have h₁ := Real.cos_le_one_sub_mul_cos_sq hx'
    have h₂ : x^2/Real.pi^2 ≤ 1 :=
      (div_le_one (by positivity)).mpr (by simpa using pow_le_pow_left₀ (abs_nonneg x) hx' 2)
    unfold q
    have h₃ : 0 ≤ a*x^2/Real.pi^2 := by positivity
    simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
    linarith only [mul_le_mul_of_nonneg_left h₁ ha,h₂,h₃]
  have hInt := (integrable_exp_neg_mul_sq hq).const_mul (Real.exp (a+1))
  calc
    _ ≤ ∫ x in Icc (-Real.pi) Real.pi, Real.exp (a+1) * Real.exp (-q*x^2) :=
      setIntegral_mono_on ((continuous_phaseAngleWeight a).continuousOn.integrableOn_compact
        isCompact_Icc) hInt.integrableOn measurableSet_Icc hweight
    _ ≤ ∫ x : ℝ, Real.exp (a+1) * Real.exp (-q*x^2) :=
      setIntegral_le_integral hInt (ae_of_all _ (fun _ ↦ by positivity))
    _ = _ := by
      rw [integral_const_mul,integral_gaussian,
        show Real.pi / q = Real.pi^3 / (1+a) by unfold q; rw [div_div_eq_mul_div]; ring,
        Real.sqrt_div (by positivity),width,div_eq_mul_inv]

theorem density_lower {a x : ℝ} (ha : 0 ≤ a) (hx : x ∈ arc a) :
    1 ≤ (massConstant * width a) * (phaseAngleWeight a x / phaseAngleNormalizer a) := by
  have hAbs : |x| ≤ width a / 2 := abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
  have hWidth : (1+a) * width a ^ 2 = 1 := by
    rw [width,inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]
  have hCost : a * (x^2/2) ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg x) hAbs 2
    rw [sq_abs] at h
    nlinarith only [mul_le_mul_of_nonneg_left h ha,hWidth,sq_nonneg (width a)]
  have hExp : Real.exp (a-1) ≤ phaseAngleWeight a x := by
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := x)) ha]
  rw [← mul_div_assoc,le_div_iff₀ (phaseAngleNormalizer_pos a),one_mul]
  refine (normalizer_le ha).trans ?_
  have hw := width_pos ha
  calc
    _ = (massConstant * width a) * Real.exp (a-1) := by
      rw [show a+1=2+(a-1) by ring,Real.exp_add,massConstant]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hExp (by unfold massConstant; positivity)

end NHBandPoisson.ExpandedPhase
