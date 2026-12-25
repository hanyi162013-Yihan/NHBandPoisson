module

public import NHBandPoisson.KernelSphereFirstCoordinate
public import NHBandPoisson.KernelThetaCofactorLaw
public import NHBandPoisson.GaussianRadial

/-! The squared first coordinate of the complex sphere has the beta
density used by the terminal angular integral. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_complex_norm_sq {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z : ℂ, F (‖z‖ ^ 2)) =
      ENNReal.ofReal Real.pi * ∫⁻ t in Ioi (0 : ℝ), F t := by
  let R (r : ℝ) := ENNReal.ofReal r * F (r ^ 2)
  have hR : Measurable R := ENNReal.measurable_ofReal.mul (hF.comp (measurable_id.pow_const _))
  rw [← Complex.lintegral_comp_polarCoord_symm]
  calc
    _ = ∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi, R p.1 := by
      refine lintegral_congr fun p ↦ ?_
      dsimp only [R]
      rw [Complex.norm_polarCoord_symm, sq_abs, smul_eq_mul]
    _ = (∫⁻ r in Ioi (0 : ℝ), R r) * ENNReal.ofReal (2 * Real.pi) := by
      change (∫⁻ p in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
        R p.1 ∂(volume : Measure ℝ).prod volume) = _
      have hRp : AEMeasurable (fun p : ℝ × ℝ ↦ R p.1) ((volume : Measure ℝ).prod volume) :=
        (hR.comp measurable_fst).aemeasurable
      rw [setLIntegral_prod _ hRp.restrict]
      simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add,
        ← two_mul]
      exact lintegral_mul_const _ hR
    _ = ENNReal.ofReal Real.pi * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * r) * F (r ^ 2) := by
      rw [← lintegral_mul_const _ hR, ← lintegral_const_mul _ (by fun_prop)]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
      have hr' : 0 ≤ r := hr.le
      unfold R
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ac_rfl
    _ = _ := congrArg (ENNReal.ofReal Real.pi * ·) (lintegral_Ioi_of_square F).symm

theorem lintegral_kernelTheta_density (k : ℕ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ θ, F θ ∂kernelThetaLaw (k + 1)) =
      ∫⁻ θ in Ioo (0 : ℝ) 1, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (1 - θ) ^ k) * F θ := by
  let G (t : ℝ) := (Iio (1 : ℝ)).indicator
    (fun s ↦ ENNReal.ofReal ((((k + 1 : ℕ) : ℝ) / Real.pi) * (1 - s) ^ k) * F s) t
  have hG : Measurable G := (Measurable.mul (by fun_prop) hF).indicator measurableSet_Iio
  have hSq : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2) := continuous_norm.measurable.pow_const _
  unfold kernelThetaLaw
  have hθ : Measurable (fun o : Fin (k + 2) → ℂ ↦ ‖o 0‖ ^ 2) := by fun_prop
  rw [lintegral_map hF hθ]
  have hFirst : Measurable (fun z : ℂ ↦ F (‖z‖ ^ 2)) := hF.comp hSq
  rw [lintegral_kernelSphere_firstCoordinate k hFirst]
  have hEq (z : ℂ) : kernelSphereFirstDensity k z * F (‖z‖ ^ 2) = G (‖z‖ ^ 2) := by
    have hMem : z ∈ Metric.ball (0 : ℂ) 1 ↔ ‖z‖ ^ 2 ∈ Iio (1 : ℝ) := by
      rw [Metric.mem_ball, dist_zero_right, mem_Iio]
      have h := (sq_lt_sq₀ (norm_nonneg z) (by norm_num : (0 : ℝ) ≤ 1)).symm
      simpa only [one_pow] using h
    unfold kernelSphereFirstDensity G
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · rw [indicator_of_mem hz, indicator_of_mem (hMem.mp hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt hMem.mpr hz), zero_mul]
  simp_rw [hEq]
  rw [lintegral_complex_norm_sq hG]
  unfold G
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    inter_comm, Ioi_inter_Iio,
    ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with θ hθ
  have hNonneg : 0 ≤ (((k + 1 : ℕ) : ℝ) / Real.pi) * (1 - θ) ^ k :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (pow_nonneg (sub_nonneg.mpr hθ.2.le) _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le]
  congr 2
  field_simp [Real.pi_ne_zero]

end NHBandPoisson
