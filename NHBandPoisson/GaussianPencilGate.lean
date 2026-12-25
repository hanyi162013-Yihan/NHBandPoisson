module

public import NHBandPoisson.GaussianRadial
public import Mathlib.Probability.Distributions.Exponential

/-! The Gaussian event used to compare the physical pinned row with
the random pencil in the multiple-hit estimate. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem circularGaussian_measure_norm_gt {σ : ℝ≥0} (hσ : 0<σ) (z : ℂ) :
    circularGaussian σ {w | ‖z‖<‖w‖}=
      ENNReal.ofReal (Real.exp (-‖z‖^2/(2*(σ:ℝ)))) := by
  let r : ℝ := (2*(σ:ℝ))⁻¹
  have hr : 0<r := by unfold r; positivity
  let : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hM : Measurable (fun w : ℂ ↦ ‖w‖^2) := (continuous_norm.pow 2).measurable
  have he : {w : ℂ | ‖z‖<‖w‖}=(fun w : ℂ ↦ ‖w‖^2) ⁻¹' Set.Ioi (‖z‖^2) := by
    ext w
    exact (sq_lt_sq₀ (norm_nonneg z) (norm_nonneg w)).symm
  rw [he,← Measure.map_apply hM measurableSet_Ioi,circularGaussian_map_norm_sq hσ]
  change expMeasure r (Set.Ioi (‖z‖^2))=_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (expMeasure r) _)]
  congr 1
  change (expMeasure r).real (Set.Ioi (‖z‖^2))=_
  rw [← Set.compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,← cdf_eq_real,
    cdf_expMeasure_eq hr,ite_eq_left (by positivity : 0≤‖z‖^2),sub_sub_cancel]
  congr 1
  unfold r
  ring

set_option maxHeartbeats 950000 in
theorem lintegral_exp_shift_circularGaussian {σ : ℝ≥0} (hσ : 0<σ) (z : ℂ) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (-‖y-z‖^2/(2*(σ:ℝ)))) ∂circularGaussian σ)=
      ENNReal.ofReal ((1/2:ℝ)*Real.exp (-‖z‖^2/(4*(σ:ℝ)))) := by
  let τ : ℝ≥0 := σ/2
  let c := ((1/2:ℝ):ℂ)*z
  let K := ENNReal.ofReal ((1/2:ℝ)*Real.exp (-‖z‖^2/(4*(σ:ℝ))))
  let E (y : ℂ) := ENNReal.ofReal (Real.exp (-‖y-z‖^2/(2*(σ:ℝ))))
  have hτ : 0<τ := by unfold τ; positivity
  have hE : Measurable E := by unfold E; fun_prop
  have hs (y : ℂ) : ‖y-z‖^2+‖y‖^2=2*‖y-c‖^2+‖z‖^2/2 := by
    unfold c
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add]
    ring
  have hp (y : ℂ) : circularGaussianDensity σ y*E y=K*circularGaussianDensity τ (y-c) := by
    unfold E K
    rw [circularGaussianDensity_eq_radial hσ,circularGaussianDensity_eq_radial hτ,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    apply congrArg ENNReal.ofReal
    have hσ' : 0<(σ:ℝ) := NNReal.coe_pos.mpr hσ
    have hτ' : (τ:ℝ)=(σ:ℝ)/2 := rfl
    rw [hτ',mul_assoc,← Real.exp_add]
    calc
      _ = (2*Real.pi*(σ:ℝ))⁻¹*Real.exp (-(‖y-z‖^2+‖y‖^2)/(2*(σ:ℝ))) := by
        congr 2
        ring
      _ = _ := by
        rw [hs,show -(2*‖y-c‖^2+‖z‖^2/2)/(2*(σ:ℝ))=
          -‖z‖^2/(4*(σ:ℝ))+-‖y-c‖^2/(2*((σ:ℝ)/2)) by ring]
        rw [Real.exp_add]
        ring
  change (∫⁻ y, E y ∂circularGaussian σ)=K
  rw [circularGaussian_eq_withDensity hσ.ne',
    lintegral_withDensity_eq_lintegral_mul _ (measurable_circularGaussianDensity σ) hE]
  change (∫⁻ y, circularGaussianDensity σ y*E y)=K
  simp_rw [hp]
  have hρ : Measurable (fun y : ℂ ↦ circularGaussianDensity τ (y-c)) :=
    (measurable_circularGaussianDensity τ).comp (continuous_id.sub continuous_const).measurable
  rw [lintegral_const_mul _ hρ]
  change K*(∫⁻ y, circularGaussianDensity τ (y+(-c)))=K
  rw [lintegral_add_right_eq_self]
  have hM : (∫⁻ y, circularGaussianDensity τ y)=1 := by
    calc
      _ = ((volume : Measure ℂ).withDensity (circularGaussianDensity τ)) Set.univ := by
        rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      _ = _ := by rw [← circularGaussian_eq_withDensity hτ.ne',measure_univ]
  rw [hM,mul_one]

/-- Two independent centered row actions make the pencil coefficient
have squared modulus above one half with the stated probability. -/
theorem circularGaussian_pencilGate {σ : ℝ≥0} (hσ : 0<σ) (z : ℂ) :
    ((circularGaussian σ).prod (circularGaussian σ)) {p : ℂ × ℂ | ‖p.1-z‖<‖p.2‖}=
      ENNReal.ofReal ((1/2:ℝ)*Real.exp (-‖z‖^2/(4*(σ:ℝ)))) := by
  let S : Set (ℂ × ℂ) := {p | ‖p.1-z‖<‖p.2‖}
  have hS : MeasurableSet S := measurableSet_lt ((continuous_fst.sub continuous_const).norm.measurable)
    continuous_snd.norm.measurable
  change ((circularGaussian σ).prod (circularGaussian σ)) S=_
  rw [Measure.prod_apply hS]
  have h (y : ℂ) : circularGaussian σ (Prod.mk y ⁻¹' S)=
      ENNReal.ofReal (Real.exp (-‖y-z‖^2/(2*(σ:ℝ)))) := circularGaussian_measure_norm_gt hσ (y-z)
  simp_rw [h]
  exact lintegral_exp_shift_circularGaussian hσ z

end NHBandPoisson
