module

public import NHBandPoisson.SharedNearestConditionalGaussianLimit
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The cubic moment of the planar Gaussian bound gives the error
constant in the shared-nearest asymptotic. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set

namespace NHBandPoisson.PlanarPoissonSample

theorem integral_cubic_norm_exp_neg_radialArea :
    Integrable (fun z : ℂ ↦ ‖z‖^3 * Real.exp (-radialArea z)) volume ∧
      (∫ z : ℂ, ‖z‖^3 * Real.exp (-radialArea z)) = 3 / (4 * Real.pi) := by
  let H (x : ℝ) := Real.exp (-x) * x ^ ((5 / 2 : ℝ) - 1)
  let c := (Real.pi * Real.sqrt Real.pi)⁻¹
  have hPos : 0 < Real.sqrt Real.pi := Real.sqrt_pos_of_pos Real.pi_pos
  have hH : Integrable H ((volume : Measure ℝ).restrict (Ici 0)) := by
    rw [← restrict_Ioi_eq_restrict_Ici]
    exact Real.GammaIntegral_convergent (show (0 : ℝ) < 5 / 2 by norm_num)
  have hEq (z : ℂ) : ‖z‖^3 * Real.exp (-radialArea z) = c * H (radialArea z) := by
    have hP : radialArea z ^ ((5 / 2 : ℝ) - 1) =
        Real.pi * Real.sqrt Real.pi * ‖z‖^3 := by
      rw [show (5 / 2 : ℝ) - 1 = 1 + 1 / 2 by norm_num,
        Real.rpow_add_of_nonneg (radialArea_nonneg _) (by norm_num) (by norm_num), Real.rpow_one,
        ← Real.sqrt_eq_rpow, radialArea, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (norm_nonneg _)]
      ring
    change ‖z‖^3 * Real.exp (-radialArea z) = c * (Real.exp (-radialArea z) * _)
    rw [hP]
    unfold c
    field_simp [hPos.ne', Real.pi_ne_zero]
  have hMapped : Integrable (H ∘ radialArea) (volume : Measure ℂ) := by
    have h : Integrable H ((volume : Measure ℂ).map radialArea) := by rw [volume_map_radialArea]; exact hH
    exact (integrable_map_measure h.aestronglyMeasurable continuous_radialArea.measurable.aemeasurable).mp h
  refine ⟨(hMapped.const_mul c).congr (ae_of_all _ fun z ↦ (hEq z).symm), ?_⟩
  simp_rw [hEq]
  rw [integral_const_mul]
  have hHM : Measurable H := by
    unfold H
    fun_prop
  rw [← integral_map continuous_radialArea.measurable.aemeasurable hHM.aestronglyMeasurable, volume_map_radialArea,
    ← restrict_Ioi_eq_restrict_Ici]
  change c * (∫ x in Ioi 0, Real.exp (-x) * x ^ ((5 / 2 : ℝ) - 1)) = _
  rw [← Real.Gamma_eq_integral (show (0 : ℝ) < 5 / 2 by norm_num),
    show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0),
    show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Real.Gamma_one_half_eq]
  unfold c
  field_simp [hPos.ne', Real.pi_ne_zero]
  ring

end NHBandPoisson.PlanarPoissonSample
