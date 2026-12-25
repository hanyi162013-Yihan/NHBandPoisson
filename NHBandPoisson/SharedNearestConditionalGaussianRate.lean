module

public import NHBandPoisson.SharedNearestQuantitativeAsymptotic

/-! The total variation error of the conditional midpoint law is at
most three divided by pi and the half-separation. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem abs_real_conditionalSharedNearestMidpointLaw_sub_gaussian_le
    {R : ℝ} (hR : 0 < R) {B : Set ℂ} (hB : MeasurableSet B) :
    |(conditionalSharedNearestMidpointLaw R).real B -
      (circularGaussian ((4 * Real.pi.toNNReal)⁻¹)).real B| ≤ 3 / (Real.pi * R) := by
  let f := scaledSharedNearestDensity R
  let g (z : ℂ) := Real.exp (-(2 * radialArea z))
  let M := ∫ z, f z
  let e := M - 1/2
  let u := ∫ z in B, f z - g z
  let v := ∫ z in B, g z
  have hF : Integrable f volume := integrable_scaledSharedNearestDensity R
  have hG : Integrable g volume := (integral_exp_neg_smul_radialArea_volume (s := 2) (by norm_num)).1
  have hGmass : (∫ z, g z) = 1/2 := by
    simpa only [g, one_div] using (integral_exp_neg_smul_radialArea_volume (s := 2) (by norm_num)).2
  have he := integral_scaledSharedNearestDensity_error hR
  change 0 ≤ e ∧ e ≤ 3 / (2 * Real.pi * R) at he
  have hM : 1/2 ≤ M := by linarith only [he.1, show e = M - 1/2 from rfl]
  have hM₀ : 0 < M := (by norm_num : (0 : ℝ) < 1/2).trans_le hM
  have hInv : M⁻¹ ≤ 2 := by
    simpa only [one_div, inv_div, div_one, inv_inv] using
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1/2) hM
  have hInt : (∫ z, f z - g z) = e := by rw [integral_sub hF hG, hGmass]
  have hU₀ : 0 ≤ u := integral_nonneg (scaledSharedNearestDensity_sub_nonneg R)
  have hU : u ≤ e := (setIntegral_le_integral (hF.sub hG) (ae_of_all _ (scaledSharedNearestDensity_sub_nonneg R))).trans_eq hInt
  have hV₀ : 0 ≤ v := integral_nonneg (fun _ ↦ Real.exp_nonneg _)
  have hV : v ≤ 1/2 := (setIntegral_le_integral hG (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).trans_eq hGmass
  have hMulU := mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr hM₀.le)
  have hMulV : (2 - M⁻¹) * v ≤ M⁻¹ * e := by
    refine (mul_le_mul_of_nonneg_left hV (sub_nonneg.mpr hInv)).trans_eq ?_
    unfold e
    field_simp [hM₀.ne']
  have hEq : (conditionalSharedNearestMidpointLaw R).real B -
      (circularGaussian ((4 * Real.pi.toNNReal)⁻¹)).real B =
        M⁻¹ * u - (2 - M⁻¹) * v := by
    rw [real_conditionalSharedNearestMidpointLaw_eq_setIntegral R hB, real_circularGaussian_sharedNearestLimit_eq_setIntegral hB]
    change (∫ z in B, M⁻¹ * f z) - (∫ z in B, 2 * g z) = _
    rw [integral_const_mul, integral_const_mul, show u = (∫ z in B, f z) - v from
      integral_sub hF.integrableOn hG.integrableOn]
    ring
  rw [hEq]
  have hAbs : |M⁻¹ * u - (2 - M⁻¹) * v| ≤ M⁻¹ * e := by
    apply abs_le.mpr
    constructor
    · linarith only [hMulV, mul_nonneg (inv_nonneg.mpr hM₀.le) hU₀]
    · linarith only [hMulU, mul_nonneg (sub_nonneg.mpr hInv) hV₀]
  exact hAbs.trans (((mul_le_mul_of_nonneg_right hInv he.1).trans
    (mul_le_mul_of_nonneg_left he.2 (by norm_num))).trans_eq (by ring))

end NHBandPoisson.PlanarPoissonSample
