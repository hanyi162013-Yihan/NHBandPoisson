module

public import NHBandPoisson.ReciprocalGaussianGammaFactorTaylor
public import NHBandPoisson.ReciprocalGaussianGammaFactorDerivative
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The positive-argument derivative of the leading gamma integral
is bounded by its first gamma moment. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def reciprocalGaussianGammaFactorSlopeIntegrand (b x t : ℝ) : ℝ :=
  t^(-1/4:ℝ)*((-1/4:ℝ)*(1+x*t)^(-5/4:ℝ)*t)*Real.exp (-b^2*t)

def reciprocalGaussianGammaFactorSlope (b x : ℝ) : ℝ :=
  b/(Real.sqrt Real.pi*Real.Gamma (3/4))*
    (∫ t in Ioi (0:ℝ), reciprocalGaussianGammaFactorSlopeIntegrand b x t)

private theorem norm_reciprocalGaussianGammaFactorSlopeIntegrand_le
    (b : ℝ) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    ‖reciprocalGaussianGammaFactorSlopeIntegrand b x t‖ ≤
      (1/4)*reciprocalGaussianGammaMomentIntegrand b 1 t := by
  let r := (1+x*t)^(-5/4:ℝ)
  have h1 : 1 ≤ 1+x*t := le_add_of_nonneg_right (mul_nonneg hx ht)
  have hR : 0 ≤ r := Real.rpow_nonneg (zero_le_one.trans h1) _
  have hR' : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have hM : 0 ≤ (1/4)*reciprocalGaussianGammaMomentIntegrand b 1 t := by
    unfold reciprocalGaussianGammaMomentIntegrand
    positivity
  rw [show reciprocalGaussianGammaFactorSlopeIntegrand b x t =
      -((1/4)*reciprocalGaussianGammaMomentIntegrand b 1 t*r) by
    unfold reciprocalGaussianGammaFactorSlopeIntegrand reciprocalGaussianGammaMomentIntegrand r
    rw [pow_one]
    ring,Real.norm_eq_abs,abs_neg,abs_of_nonneg (mul_nonneg hM hR)]
  exact mul_le_of_le_one_right hM hR'

set_option maxHeartbeats 3900000 in
theorem integrableOn_and_hasDerivAt_reciprocalGaussianGammaFactor {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    IntegrableOn (reciprocalGaussianGammaFactorSlopeIntegrand b x) (Ioi 0) ∧
      HasDerivAt (reciprocalGaussianGammaFactor b) (reciprocalGaussianGammaFactorSlope b x) x := by
  let c := b/(Real.sqrt Real.pi*Real.Gamma (3/4))
  let F (y t : ℝ) := t^(-1/4:ℝ)*(1+y*t)^(-1/4:ℝ)*Real.exp (-b^2*t)
  let D := reciprocalGaussianGammaFactorSlopeIntegrand b
  let J := Ioi (0:ℝ)
  let B (t : ℝ) := (1/4)*reciprocalGaussianGammaMomentIntegrand b 1 t
  have hJ : MeasurableSet J := measurableSet_Ioi
  have hB : IntegrableOn B J := (integrableOn_reciprocalGaussianGammaMomentIntegrand hb 1).const_mul _
  have hF₀ (y : ℝ) (hy : 0 < y) : IntegrableOn (F y) J :=
    integrableOn_fractionalGammaFactorIntegrand hb hy.le
  have hF : ∀ᶠ y : ℝ in 𝓝 x, AEStronglyMeasurable (F y) (volume.restrict J) :=
    Filter.Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ (hF₀ y hy).aestronglyMeasurable
  have hDT : ContinuousOn (D x) J := by
    have h₁ : ContinuousOn (fun t : ℝ ↦ t^(-1/4:ℝ)) J :=
      continuous_id.continuousOn.rpow_const fun t ht ↦ Or.inl (show 0 < t from ht).ne'
    have h₂ : ContinuousOn (fun t : ℝ ↦ (1+x*t)^(-5/4:ℝ)) J :=
      ((continuous_id.const_mul x).const_add 1).continuousOn.rpow_const fun t ht ↦
        Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hx.le (show 0 < t from ht).le)).ne'
    have h₃ : ContinuousOn (fun t : ℝ ↦ Real.exp (-b^2*t)) J :=
      (Real.continuous_exp.comp (continuous_id.const_mul (-b^2))).continuousOn
    exact (h₁.mul ((continuousOn_const.mul h₂).mul continuous_id.continuousOn)).mul h₃
  have hBound : ∀ᵐ t ∂volume.restrict J, ∀ y ∈ Ioi (0:ℝ), ‖D y t‖ ≤ B t := by
    filter_upwards [ae_restrict_mem (μ:=volume) hJ] with t ht
    intro y hy
    exact norm_reciprocalGaussianGammaFactorSlopeIntegrand_le b (show 0 < y from hy).le
      (show 0 < t from ht).le
  have hDeriv : ∀ᵐ t ∂volume.restrict J, ∀ y ∈ Ioi (0:ℝ), HasDerivAt (F · t) (D y t) y := by
    filter_upwards [ae_restrict_mem (μ:=volume) hJ] with t ht
    intro y hy
    have h₁ : 0 < 1+y*t :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (show 0 < y from hy).le (show 0 < t from ht).le)
    exact ((hasDerivAt_inverseQuarterAffine h₁).const_mul (t^(-1/4:ℝ))).mul_const (Real.exp (-b^2*t))
  obtain ⟨hI,h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioi_mem_nhds hx) hF (hF₀ x hx) (hDT.aestronglyMeasurable hJ) hBound hB hDeriv
  exact ⟨hI,h.const_mul c⟩

theorem hasDerivAt_reciprocalGaussianGammaFactor {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    HasDerivAt (reciprocalGaussianGammaFactor b) (reciprocalGaussianGammaFactorSlope b x) x :=
  (integrableOn_and_hasDerivAt_reciprocalGaussianGammaFactor hb hx).2

theorem abs_reciprocalGaussianGammaFactorSlope_le {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    |reciprocalGaussianGammaFactorSlope b x| ≤
      (3/(16*b^2))*(1/(Real.sqrt Real.pi*Real.sqrt b)) := by
  let c := b/(Real.sqrt Real.pi*Real.Gamma (3/4))
  let D := reciprocalGaussianGammaFactorSlopeIntegrand b x
  let B (t : ℝ) := (1/4)*reciprocalGaussianGammaMomentIntegrand b 1 t
  have hc : 0 ≤ c := by unfold c; positivity
  have hI : IntegrableOn D (Ioi 0) := (integrableOn_and_hasDerivAt_reciprocalGaussianGammaFactor hb hx).1
  have hB : IntegrableOn B (Ioi 0) := (integrableOn_reciprocalGaussianGammaMomentIntegrand hb 1).const_mul _
  have hEst := (norm_integral_le_integral_norm (μ:=volume.restrict (Ioi (0:ℝ))) D).trans
    (setIntegral_mono_on hI.norm hB measurableSet_Ioi fun t ht ↦
      norm_reciprocalGaussianGammaFactorSlopeIntegrand_le b hx.le (show 0 < t from ht).le)
  have hInt : c*(∫ t in Ioi (0:ℝ), B t) = (3/(16*b^2))*(1/(Real.sqrt Real.pi*Real.sqrt b)) := by
    unfold B
    rw [integral_const_mul,mul_left_comm c,normalized_reciprocalGaussianGammaMoment hb,
      reciprocalGaussianGammaFactor_zero hb,Nat.cast_one,Real.Gamma_add_one (by norm_num),pow_one]
    have hΓ : Real.Gamma (3/4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp [hΓ,hb.ne',(Real.sqrt_pos.mpr hb).ne',(Real.sqrt_pos.mpr Real.pi_pos).ne']
    norm_num
  change |c*(∫ t in Ioi (0:ℝ), D t)| ≤ _
  rw [abs_mul,abs_of_nonneg hc,← hInt,← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hEst hc

end NHBandPoisson
