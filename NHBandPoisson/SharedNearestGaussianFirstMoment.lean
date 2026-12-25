module

public import NHBandPoisson.SharedNearestGaussianBounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The mean radius under the unit planar Poisson nearest-atom law. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set

namespace NHBandPoisson.PlanarPoissonSample

theorem integral_norm_exp_neg_radialArea :
    Integrable (fun z : ℂ ↦ ‖z‖ * Real.exp (-radialArea z)) volume ∧
      (∫ z : ℂ, ‖z‖ * Real.exp (-radialArea z)) = 1 / 2 := by
  let H (x : ℝ) := Real.exp (-x) * x ^ ((3 / 2 : ℝ) - 1)
  let c := (Real.sqrt Real.pi)⁻¹
  have hPos : 0 < Real.sqrt Real.pi := Real.sqrt_pos_of_pos Real.pi_pos
  have hH : Integrable H ((volume : Measure ℝ).restrict (Ici 0)) := by
    rw [← restrict_Ioi_eq_restrict_Ici]
    exact Real.GammaIntegral_convergent (show (0 : ℝ) < 3 / 2 by norm_num)
  have hEq (z : ℂ) : ‖z‖ * Real.exp (-radialArea z) = c * H (radialArea z) := by
    have hP : radialArea z ^ ((3 / 2 : ℝ) - 1) = Real.sqrt Real.pi * ‖z‖ := by
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow, radialArea, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (norm_nonneg _)]
    change ‖z‖ * Real.exp (-radialArea z) = c * (Real.exp (-radialArea z) * _)
    rw [hP]
    unfold c
    field_simp [hPos.ne']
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
  change c * (∫ x in Ioi 0, Real.exp (-x) * x ^ ((3 / 2 : ℝ) - 1)) = _
  rw [← Real.Gamma_eq_integral (show (0 : ℝ) < 3 / 2 by norm_num),
    show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Real.Gamma_one_half_eq]
  unfold c
  field_simp [hPos.ne']

end NHBandPoisson.PlanarPoissonSample
