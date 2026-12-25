module

public import NHBandPoisson.KernelThetaDensity
public import NHBandPoisson.KernelSphereCoordinateProducts
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Exponentially tilted moments of the rescaled terminal angle,
uniform for rates below the exponential decay rate of the beta density. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem integrable_kernelTheta_boundedContinuous (k : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (kernelThetaLaw k) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (continuous_abs.comp hf).continuousOn
  refine (integrable_const C).mono' hf.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_kernelThetaLaw_bounds k] with θ hθ
  exact (Real.norm_eq_abs _).trans_le (hC ⟨θ, hθ, rfl⟩)

theorem integral_kernelTheta_identity (k : ℕ) :
    (∫ θ, θ ∂kernelThetaLaw k) = 1 / ((k + 1 : ℕ) : ℝ) := by
  unfold kernelThetaLaw
  have h : Measurable (fun o : Fin (k + 1) → ℂ ↦ ‖o 0‖ ^ 2) := by fun_prop
  have hId : AEStronglyMeasurable (fun x : ℝ ↦ x) ((kernelSphereLaw (Fin (k + 1))).map (fun o ↦ ‖o 0‖ ^ 2)) :=
    measurable_id.aestronglyMeasurable
  rw [integral_map h.aemeasurable hId]
  simpa only [Nat.cast_add, Nat.cast_one] using integral_kernelSphere_coordinate_sq k 0

private theorem setLIntegral_pow_mul_exp_neg {c : ℝ} (hc : 0 < c) (j : ℕ) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ j * Real.exp (-(c * t)))) =
      ENNReal.ofReal ((j.factorial : ℝ) / c ^ (j + 1)) := by
  have hI : IntegrableOn (fun t : ℝ ↦ t ^ j * Real.exp (-(c * t))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (j : ℝ)) (b := c)
      (by linarith only [Nat.cast_nonneg (α := ℝ) j]) zero_lt_one hc
    simpa only [Real.rpow_one, Real.rpow_natCast, neg_mul] using h
  have hN : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), 0 ≤ t ^ j * Real.exp (-(c * t)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    exact mul_nonneg (pow_nonneg ht.le _) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hI hN]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (j : ℝ) + 1) (by positivity) hc
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  rw [← Nat.cast_succ j, Real.rpow_natCast, div_pow, one_pow] at h
  apply congrArg ENNReal.ofReal
  refine h.trans ?_
  change 1 / c ^ (j + 1) * (j.factorial : ℝ) = (j.factorial : ℝ) / c ^ (j + 1)
  simp only [div_eq_mul_inv, one_mul]
  exact mul_comm (c ^ (j + 1))⁻¹ (j.factorial : ℝ)

theorem lintegral_kernelTheta_scaled_pow_exp_le (k j : ℕ) {b c : ℝ} (hc : 0 < c)
    (hGap : c * ((k + 2 : ℕ) : ℝ) ≤ (k : ℝ) - b * ((k + 2 : ℕ) : ℝ)) :
    (∫⁻ θ, ENNReal.ofReal ((((k + 2 : ℕ) : ℝ) * θ) ^ j *
        Real.exp (b * ((k + 2 : ℕ) : ℝ) * θ)) ∂kernelThetaLaw (k + 1)) ≤
      ENNReal.ofReal ((j.factorial : ℝ) / c ^ (j + 1)) := by
  let W : ℝ := (k + 2 : ℕ)
  let A : ℝ := ((k + 1 : ℕ) : ℝ) * W ^ j
  let V (θ : ℝ) := ENNReal.ofReal (θ ^ j * Real.exp (-((c * W) * θ)))
  have hW : 0 < W := by unfold W; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hF : Measurable (fun θ : ℝ ↦ ENNReal.ofReal ((W * θ) ^ j * Real.exp (b * W * θ))) := by fun_prop
  rw [lintegral_kernelTheta_density k hF]
  calc
    _ ≤ ∫⁻ θ in Ioo (0 : ℝ) 1, ENNReal.ofReal A * V θ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with θ hθ
      have hθp : 0 < θ := hθ.1
      have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2.le
      have hPow := pow_le_pow_left₀ h1θ (Real.one_sub_le_exp_neg θ) k
      rw [← Real.exp_nat_mul, mul_neg] at hPow
      have hExp : (1 - θ) ^ k * Real.exp (b * W * θ) ≤ Real.exp (-((c * W) * θ)) := by
        refine (mul_le_mul_of_nonneg_right hPow (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hGap hθp.le])
      rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (pow_nonneg h1θ _)), ← ENNReal.ofReal_mul hA]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = (A * θ ^ j) * ((1 - θ) ^ k * Real.exp (b * W * θ)) := by unfold A; rw [mul_pow]; ring
        _ ≤ (A * θ ^ j) * Real.exp (-((c * W) * θ)) :=
          mul_le_mul_of_nonneg_left hExp (mul_nonneg hA (pow_nonneg hθp.le _))
        _ = _ := by ring
    _ ≤ ∫⁻ θ in Ioi (0 : ℝ), ENNReal.ofReal A * V θ := lintegral_mono_set Ioo_subset_Ioi_self
    _ = ENNReal.ofReal (A * ((j.factorial : ℝ) / (c * W) ^ (j + 1))) := by
      rw [lintegral_const_mul _ (by unfold V; fun_prop), setLIntegral_pow_mul_exp_neg (mul_pos hc hW),
        ← ENNReal.ofReal_mul hA]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have h : ((k + 1 : ℕ) : ℝ) ≤ W := by unfold W; exact_mod_cast Nat.le_succ (k + 1)
      calc
        _ ≤ W ^ (j + 1) * ((j.factorial : ℝ) / (c * W) ^ (j + 1)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          unfold A
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_right h (pow_nonneg hW.le _)
        _ = _ := by
          rw [mul_pow]
          field_simp [hc.ne', hW.ne']

theorem integral_kernelTheta_scaled_pow_exp_le (k j : ℕ) {b c : ℝ} (hc : 0 < c)
    (hGap : c * ((k + 2 : ℕ) : ℝ) ≤ (k : ℝ) - b * ((k + 2 : ℕ) : ℝ)) :
    (∫ θ, (((k + 2 : ℕ) : ℝ) * θ) ^ j *
        Real.exp (b * ((k + 2 : ℕ) : ℝ) * θ) ∂kernelThetaLaw (k + 1)) ≤
      (j.factorial : ℝ) / c ^ (j + 1) := by
  have hInt : Integrable (fun θ : ℝ ↦ (((k + 2 : ℕ) : ℝ) * θ) ^ j *
      Real.exp (b * ((k + 2 : ℕ) : ℝ) * θ)) (kernelThetaLaw (k + 1)) :=
    integrable_kernelTheta_boundedContinuous _ (by fun_prop)
  have hNonneg : ∀ᵐ θ ∂kernelThetaLaw (k + 1),
      0 ≤ (((k + 2 : ℕ) : ℝ) * θ) ^ j * Real.exp (b * ((k + 2 : ℕ) : ℝ) * θ) := by
    filter_upwards [ae_kernelThetaLaw_bounds (k + 1)] with θ hθ
    positivity [hθ.1]
  have h := lintegral_kernelTheta_scaled_pow_exp_le k j hc hGap
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hNonneg] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

end NHBandPoisson
