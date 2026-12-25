module

public import PeriodicBands.ProjectionSelectorSampling

/-! # A fixed-radius concentration gap for the original weighted entry laws

This is the first small-ball ingredient of Lemma C.7. The constants are
uniform in the complex center and in every positive weight bounded below.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem separated_components_one_disk_zero (νpos νneg : Measure ℝ)
    {ap bn ell θ : ℝ} (hGap : bn < ap) (hell : 0 < ell) (hθ : ell ≤ θ)
    (hPos : ∀ᵐ x ∂νpos, ap ≤ x) (hNeg : ∀ᵐ x ∂νneg, x ≤ bn) (u : ℂ) :
    νpos {x : ℝ | ‖((θ * x : ℝ) : ℂ) - u‖ < ell * (ap - bn) / 4} = 0 ∨
      νneg {x : ℝ | ‖((θ * x : ℝ) : ℂ) - u‖ < ell * (ap - bn) / 4} = 0 := by
  have hθ0 : 0 < θ := hell.trans_le hθ
  have hScale := mul_le_mul_of_nonneg_right hθ (sub_nonneg.mpr hGap.le)
  have hδ : 0 < ell * (ap - bn) := mul_pos hell (sub_pos.mpr hGap)
  by_cases hu : u.re ≤ θ * (ap + bn) / 2
  · left
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hPos] with x hx
    intro he
    change ‖((θ * x : ℝ) : ℂ) - u‖ < _ at he
    have hRe := Complex.abs_re_le_norm (((θ * x : ℝ) : ℂ) - u)
    simp only [Complex.sub_re, Complex.ofReal_re] at hRe
    have hProduct := mul_le_mul_of_nonneg_left hx hθ0.le
    have hAbs := le_abs_self (θ * x - u.re)
    nlinarith
  · right
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hNeg] with x hx
    intro he
    change ‖((θ * x : ℝ) : ℂ) - u‖ < _ at he
    have hRe := Complex.abs_re_le_norm (((θ * x : ℝ) : ℂ) - u)
    simp only [Complex.sub_re, Complex.ofReal_re] at hRe
    have hProduct := mul_le_mul_of_nonneg_left hx hθ0.le
    have hAbs := neg_le_abs (θ * x - u.re)
    nlinarith [lt_of_not_ge hu]

theorem fair_component_fixed_disk_bound (νpos νneg : Measure ℝ)
    [IsProbabilityMeasure νpos] [IsProbabilityMeasure νneg]
    {ap bn ell θ : ℝ} (hGap : bn < ap) (hell : 0 < ell) (hθ : ell ≤ θ)
    (hPos : ∀ᵐ x ∂νpos, ap ≤ x) (hNeg : ∀ᵐ x ∂νneg, x ≤ bn) (u : ℂ) :
    (fairComponentMixture νpos νneg).real
      {x : ℝ | ‖((θ * x : ℝ) : ℂ) - u‖ < ell * (ap - bn) / 4} ≤ 1 / 2 := by
  obtain hZero | hZero := separated_components_one_disk_zero νpos νneg hGap hell hθ hPos hNeg u
  all_goals
    rw [fairComponentMixture, measureReal_add_apply
      (by
        simp only [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top (by norm_num) (measure_ne_top νpos _))
      (by
        simp only [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top (by norm_num) (measure_ne_top νneg _))]
    simp only [measureReal_ennreal_smul_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    have hOne := measureReal_le_one (μ := νpos)
      (s := {x : ℝ | ‖((θ * x : ℝ) : ℂ) - u‖ < ell * (ap - bn) / 4})
    have hOther := measureReal_le_one (μ := νneg)
      (s := {x : ℝ | ‖((θ * x : ℝ) : ℂ) - u‖ < ell * (ap - bn) / 4})
    have hz := congrArg ENNReal.toReal hZero
    change _ = 0 at hz
    simp only [Measure.real] at hOne hOther ⊢
    linarith

theorem direct_selected_probability_bound (μ ν ρ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (p : unitInterval) (hSample : MeasurePreserving directSelectedSample
      ((projectionSelectorAuxMeasure p ρ).prod ν) μ) (E : Set ℝ) {q : ℝ}
    (hν : ν.real E ≤ q) : μ.real E ≤ (p : ℝ) * q + (1 - (p : ℝ)) := by
  have hLaw := hSample.map_eq
  rw [directSelectedSample_map] at hLaw
  have hEq : μ.real E = (p : ℝ) * ν.real E + (1 - (p : ℝ)) * ρ.real E := by
    rw [← hLaw, measureReal_add_apply
      (by
        simp only [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top (by finiteness) (measure_ne_top ν E))
      (by
        simp only [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top (by finiteness) (measure_ne_top ρ E))]
    simp only [measureReal_ennreal_smul_apply, ENNReal.coe_toReal, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq]
  rw [hEq]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hSelected := mul_le_mul_of_nonneg_left hν hp0
  have hComplement := mul_le_mul_of_nonneg_left (measureReal_le_one (μ := ρ) (s := E)) hp1
  linarith

end PeriodicBands
