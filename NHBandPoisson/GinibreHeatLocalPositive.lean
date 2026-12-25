module

public import NHBandPoisson.GinibreUnitaryHeatRelativeError
public import NHBandPoisson.GinibreUnitaryHeatReal

/-! The real local heat density is positive for all sufficiently
small times, uniformly on the fixed eigenangle chart. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

def ginibreUnitaryHeatReal (k : ℕ) (t : ℝ) (u : ComplexUnitary (Fin k)) : ℝ :=
  (ginibreUnitarySpectralHeat k t u).re

theorem continuous_ginibreUnitaryHeatReal (k : ℕ) (t : ℝ) :
    Continuous (ginibreUnitaryHeatReal k t) :=
  Complex.continuous_re.comp (ginibreUnitarySpectralHeat k t).continuous

theorem ofReal_ginibreUnitaryHeatReal (k : ℕ) (t : ℝ) (ht : 0<t)
    (u : ComplexUnitary (Fin k)) :
    (ginibreUnitaryHeatReal k t u:ℂ)=ginibreUnitarySpectralHeat k t u := by
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im,ginibreUnitarySpectralHeat_im_eq_zero t ht]

theorem integral_ginibreUnitaryHeatReal (k : ℕ) (t : ℝ) (ht : 0<t) :
    (∫ u, ginibreUnitaryHeatReal k t u ∂complexUnitaryHaar (Fin k))=1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [ofReal_ginibreUnitaryHeatReal k t ht]
  rw [integral_ginibreUnitarySpectralHeat t ht,Complex.ofReal_one]

theorem ginibreHeat_exp_small_le (t : ℝ) (ht : 0<t) :
    Real.exp (-1/(2*t)) ≤ 2*t := by
  have h := Real.add_one_le_exp (1/(2*t))
  rw [show (-1:ℝ)/(2*t)=-(1/(2*t)) by ring,Real.exp_neg]
  apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
  have he := mul_le_mul_of_nonneg_left h (show 0≤2*t by positivity)
  have hs : (2*t)*(1/(2*t))=1 := by field_simp
  rw [mul_add,hs,mul_one] at he
  linarith

theorem exists_ginibreHeatAngleReadout_re_pos (k : ℕ) :
    ∃ t₀ : ℝ, 0<t₀ ∧ t₀≤1 ∧ ∀ (t : ℝ) (θ : Fin k → ℝ), 0<t → t≤t₀ →
      (∀ i, |θ i|<ginibreHeatChartRadius k) →
      0<(ginibreHeatAngleReadout t θ).re := by
  obtain ⟨C,hC,hRel⟩ := exists_norm_ginibreHeatAngleReadout_relative k
  let t₀ := min 1 (4*C)⁻¹
  have ht₀ : 0<t₀ := lt_min zero_lt_one (by positivity)
  have ht₀₁ : t₀≤1 := min_le_left _ _
  refine ⟨t₀,ht₀,ht₀₁,fun t θ ht htSmall hθ ↦ ?_⟩
  let s := ginibreUnitaryWrapSinc θ
  let Q := ginibreHeatAnglePrefactor k t*ginibreHeatDiagonalGaussian t θ
  let q := (ginibreHeatAngleReadout t θ).re
  have hs : 0<s := (ginibreUnitaryWrapSinc_neg_log_bounds θ
    (ginibreHeatChartRadius_pos k).le
    ((ginibreHeatChartRadius_lt k).le.trans (ginibreHeatCauchyRadius_le_half k))
    (fun i ↦ (hθ i).le)).1
  have hQ : 0<Q := mul_pos (ginibreHeatAnglePrefactor_pos k t ht) (Real.exp_pos _)
  have hq : (q:ℂ)=ginibreHeatAngleReadout t θ := ofReal_ginibreUnitaryHeatReal k t ht _
  have hSmall : C*Real.exp (-1/(2*t))≤1/2 := by
    have hh : t*(4*C)≤1 := (le_div_iff₀ (show 0<4*C by positivity)).mp
      (by simpa only [one_div] using htSmall.trans (min_le_right (1:ℝ) (4*C)⁻¹))
    nlinarith [mul_le_mul_of_nonneg_left (ginibreHeat_exp_small_le t ht) hC.le]
  have h := (hRel t θ ht (htSmall.trans ht₀₁) hθ).trans hSmall
  change ‖(s:ℂ)*ginibreHeatAngleReadout t θ/(Q:ℂ)-1‖≤1/2 at h
  rw [← hq,← Complex.ofReal_mul,← Complex.ofReal_div,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  have hLower : 0<s*q/Q := by linarith [(abs_le.mp h).1]
  exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hQ).mp hLower) hs.le

end NHBandPoisson
