module

public import NHBandPoisson.QuadraticOpenEndpointDrift
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A bounded continuous function is determined by its averages against
Gaussian translates with one fixed positive variance. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

set_option maxHeartbeats 1850000 in
theorem eq_const_of_integral_gaussianReal_translate_eq
    {σ : ℝ≥0} (hσ : 0 < σ) {f : ℝ → ℝ} (hf : Continuous f)
    {B c : ℝ} (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B)
    (hMean : ∀ a, (∫ x,f x ∂gaussianReal a σ) = c) :
    f = fun _ ↦ c := by
  let γ := gaussianReal 0 σ
  let g (x : ℝ) := ENNReal.ofReal (f x)
  let M := γ.withDensity g
  let C := ENNReal.ofReal c
  let P := C • γ
  have hfI : Integrable f γ := Integrable.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hB x).1]; exact (hB x).2)
  have hNN : 0 ≤ᵐ[γ] f := ae_of_all _ fun x ↦ (hB x).1
  have hc : 0 ≤ c := (hMean 0).symm ▸ integral_nonneg (fun x ↦ (hB x).1)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp hf.measurable
  have hMass : M univ = C := by
    change γ.withDensity g univ = C
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact ((ofReal_integral_eq_lintegral_ofReal hfI hNN).symm).trans (congrArg ENNReal.ofReal (hMean 0))
  have hPMass : P univ = C := by simp only [P,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  let _ : IsFiniteMeasure M := ⟨by rw [hMass]; exact ENNReal.ofReal_lt_top⟩
  let _ : IsFiniteMeasure P := ⟨by rw [hPMass]; exact ENNReal.ofReal_lt_top⟩
  have hMoment : mgf id P = mgf id M := by
    funext t
    have h := hMean (t*(σ:ℝ))
    rw [← zero_add (t*(σ:ℝ)), ← gaussianReal_tilted_linear 0 t σ] at h
    let Z := mgf id γ t
    have hZ : 0 < Z := mgf_pos (integrable_exp_mul_gaussianReal t)
    have hI := integral_tilted_mul_eq_mgf (μ := γ) (X := id) (t := t) f
    change (∫ x,f x ∂γ.tilted (fun x ↦ t*x)) =
      ∫ x,(Real.exp (t*x)/Z)*f x ∂γ at hI
    change (∫ x,f x ∂γ.tilted (fun x ↦ t*x)) = c at h
    rw [hI] at h
    simp_rw [div_mul_eq_mul_div,integral_div,div_eq_iff hZ.ne'] at h
    change (∫ x,Real.exp (t*x) ∂C • γ) = ∫ x,Real.exp (t*x) ∂γ.withDensity g
    rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hg
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [C,ENNReal.toReal_ofReal hc,smul_eq_mul,g,ENNReal.toReal_ofReal (hB _).1]
    change c*Z = ∫ x,f x*Real.exp (t*x) ∂γ
    simpa only [mul_comm (f _) (Real.exp _)] using h.symm
  have hZero : P = 0 ↔ M = 0 := by
    simp only [← Measure.measure_univ_eq_zero,hPMass,hMass]
  have hExp : integrableExpSet id P = univ := by
    apply eq_univ_of_forall
    intro t
    exact (integrable_exp_mul_gaussianReal (μ := 0) (v := σ) t).smul_measure ENNReal.ofReal_ne_top
  have hEq : P = M := by
    apply Measure.ext_of_complexMGF_id_eq
    funext z
    apply eqOn_complexMGF_of_mgf' hMoment hZero
    simp [hExp]
  have hD : γ.withDensity g = γ.withDensity (fun _ ↦ C) := by
    rw [show γ.withDensity g = M from rfl,← hEq,withDensity_const]
  have hA := (withDensity_eq_iff_of_sigmaFinite hg.aemeasurable measurable_const.aemeasurable).mp hD
  have hF : f =ᵐ[(volume : Measure ℝ)] (fun _ ↦ c) := by
    filter_upwards [(gaussianReal_absolutelyContinuous' 0 hσ.ne').ae_le hA] with x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (hB x).1 hc).mp hx
  exact Measure.eq_of_ae_eq hF hf continuous_const

end NHBandPoisson

