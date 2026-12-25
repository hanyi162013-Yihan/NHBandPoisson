module

public import NHBandPoisson.GaussianInverseMoment

/-! Scaling the normalizing coordinate in a Gaussian row action. -/

@[expose] public section

open scoped NNReal ENNReal BigOperators

namespace NHBandPoisson

variable {J : Type*} [Fintype J]

theorem coe_gaussianRowActionVariance_div (σ : ℝ≥0) (a : J → ℂ) (c : ℂ) :
    (gaussianRowActionVariance σ (fun j ↦ a j / c) : ℝ) =
      (gaussianRowActionVariance σ a : ℝ) / ‖c‖ ^ 2 := by
  unfold gaussianRowActionVariance
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm, norm_div, div_pow,
    Finset.sum_div, mul_div_assoc]

/-- The inverse squared coordinate from the chart converts the density
of the normalized row action to the density of its original action. -/
theorem circularGaussianDensity_normalized_row {σ : ℝ≥0} (hσ : 0 < σ)
    (a : J → ℂ) (ha : ∃ j, a j ≠ 0) {c : ℂ} (hc : c ≠ 0) (u : ℂ) :
    ENNReal.ofReal ((‖c‖ ^ 2)⁻¹) * circularGaussianDensity
      (gaussianRowActionVariance σ (fun j ↦ a j / c)) u =
      circularGaussianDensity (gaussianRowActionVariance σ a) (c*u) := by
  let v : ℝ≥0 := gaussianRowActionVariance σ a
  let w : ℝ≥0 := gaussianRowActionVariance σ (fun j ↦ a j / c)
  have hv : 0 < v := gaussianRowActionVariance_pos hσ ha
  have hw : 0 < w := by
    obtain ⟨j,hj⟩ := ha
    exact gaussianRowActionVariance_pos hσ ⟨j,div_ne_zero hj hc⟩
  have hvc : 0 < (v : ℝ) := by exact_mod_cast hv
  have hc' : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
  change ENNReal.ofReal ((‖c‖ ^ 2)⁻¹) * circularGaussianDensity w u =
    circularGaussianDensity v (c*u)
  rw [circularGaussianDensity_eq_radial hw, circularGaussianDensity_eq_radial hv,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hc'.le)]
  congr 1
  rw [show (w : ℝ) = (v : ℝ) / ‖c‖ ^ 2 from coe_gaussianRowActionVariance_div σ a c,
    norm_mul, mul_pow]
  have he : -‖u‖ ^ 2 / (2 * ((v : ℝ) / ‖c‖ ^ 2)) =
      -(‖c‖ ^ 2 * ‖u‖ ^ 2) / (2 * (v : ℝ)) := by
    field_simp [hc'.ne', hvc.ne']
  rw [he]
  field_simp [hc'.ne', hvc.ne', Real.pi_ne_zero]

end NHBandPoisson
