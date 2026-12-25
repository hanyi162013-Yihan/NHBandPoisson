module

public import NHBandPoisson.ConditionalLowerTailDeficitLaw
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! The exact density of the deficit under a positive-probability cutoff. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

private theorem map_withDensity_measurableEquiv {α γ : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] (μ : Measure α)
    (f : α → ℝ≥0∞) (e : α ≃ᵐ γ) :
    (μ.withDensity f).map e = (μ.map e).withDensity (fun y ↦ f (e.symm y)) := by
  ext1 s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs,
    lintegral_map_equiv]
  apply lintegral_congr
  intro x
  by_cases hx : e x ∈ s
  · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ e ⁻¹' s from hx), e.symm_apply_apply]
  · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ e ⁻¹' s from hx)]

theorem map_withDensity_real_affine (g : ℝ → ℝ≥0∞) (hg : Measurable g) {a : ℝ}
    (ha : a ≠ 0) (b : ℝ) :
    (volume.withDensity g).map (fun x : ℝ ↦ a*x+b) =
      volume.withDensity (fun y ↦ ENNReal.ofReal |a⁻¹| * g ((y-b)/a)) := by
  let e : ℝ ≃ᵐ ℝ :=
    { toFun := fun x ↦ a*x+b
      invFun := fun y ↦ (y-b)/a
      left_inv := fun x ↦ by change (a*x+b-b)/a = x; field_simp; ring
      right_inv := fun y ↦ by change a*((y-b)/a)+b = y; field_simp; ring
      measurable_toFun := (measurable_const_mul a).add_const b
      measurable_invFun := (measurable_id.sub_const b).div_const a }
  have hvol : (volume : Measure ℝ).map e = ENNReal.ofReal |a⁻¹| • volume := by
    change (volume : Measure ℝ).map ((fun y : ℝ ↦ y+b) ∘ (fun x : ℝ ↦ a*x)) = _
    rw [← Measure.map_map (measurable_add_const b) (measurable_const_mul a),
      Real.map_volume_mul_left ha, Measure.map_smul _ (measurable_add_const b).aemeasurable,
      map_add_right_eq_self]
  have hMeas : Measurable (fun y ↦ g (e.symm y)) := hg.comp e.symm.measurable
  change (volume.withDensity g).map e = _
  rw [map_withDensity_measurableEquiv, hvol, withDensity_smul_measure,
    ← withDensity_smul _ hMeas]
  rfl

/-- The nonnegative-threshold density of the deficit, with zero mass below zero. -/
def lowerTailDeficitDensity (f : ℝ → ℝ) (p x t : ℝ) : ℝ :=
  if 0 ≤ t then x^2 * f (x-t*x^2)/p else 0

theorem measurable_lowerTailDeficitDensity {f : ℝ → ℝ} (hf : Measurable f) (p x : ℝ) :
    Measurable (lowerTailDeficitDensity f p x) := by
  unfold lowerTailDeficitDensity
  apply Measurable.ite measurableSet_Ici
  · exact (measurable_const.mul (hf.comp (by fun_prop))).div_const p
  · exact measurable_const

theorem lowerTailDeficitLaw_eq_withDensity (μ : ProbabilityMeasure ℝ) {f : ℝ → ℝ}
    (hf : Measurable f)
    (hμ : (μ : Measure ℝ) = volume.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    {x : ℝ} (hx : 0 < x) (hp : 0 < (μ : Measure ℝ).real (Iic x)) :
    (lowerTailDeficitLaw μ x : Measure ℝ) = volume.withDensity
      (fun t ↦ ENNReal.ofReal (lowerTailDeficitDensity f ((μ : Measure ℝ).real (Iic x)) x t)) := by
  let P := (μ : Measure ℝ)
  let p := P.real (Iic x)
  let g := (Iic x).indicator (fun y ↦ ENNReal.ofReal (f y))
  let a : ℝ := -(x^2)⁻¹
  let b : ℝ := x⁻¹
  have hxx : 0 < x^2 := sq_pos_of_pos hx
  have ha : a ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hxx.ne')
  have hg : Measurable g := hf.ennreal_ofReal.indicator measurableSet_Iic
  have hnz : P (Iic x) ≠ 0 := by
    simpa only [p, measureReal_def] using (ENNReal.toReal_pos_iff.mp hp).1.ne'
  have hpE : ENNReal.ofReal p = P (Iic x) := ENNReal.ofReal_toReal (measure_ne_top P _)
  have hres : P.restrict (Iic x) = volume.withDensity g := by
    change (μ : Measure ℝ).restrict _ = _
    rw [hμ, restrict_withDensity measurableSet_Iic, ← withDensity_indicator measurableSet_Iic]
  have hcond : cond P (Iic x) = volume.withDensity (fun y ↦ (P (Iic x))⁻¹ * g y) := by
    change (P (Iic x))⁻¹ • P.restrict (Iic x) = _
    rw [hres, ← withDensity_smul _ hg]
    rfl
  have hAff : (fun y : ℝ ↦ (x-y)/x^2) = fun y ↦ a*y+b := by
    funext y
    unfold a b
    field_simp
    ring
  unfold lowerTailDeficitLaw
  have hG : Measurable (fun y ↦ (P (Iic x))⁻¹ * g y) := measurable_const.mul hg
  rw [conditionedObservationLaw_toMeasure_of_ne_zero _ _ hnz, hcond, hAff,
    map_withDensity_real_affine _ hG ha b]
  congr 1
  funext t
  have hInv : (t-b)/a = x-t*x^2 := by
    unfold a b
    field_simp
    ring
  have hJac : |a⁻¹| = x^2 := by simp [a, abs_of_pos hxx]
  rw [hInv, hJac, ← hpE, ← ENNReal.ofReal_inv_of_pos hp]
  have hSet : x-t*x^2 ∈ Iic x ↔ 0 ≤ t := by
    change x-t*x^2 ≤ x ↔ 0 ≤ t
    rw [sub_le_self_iff, mul_nonneg_iff_of_pos_right hxx]
  by_cases ht : 0 ≤ t
  · rw [show g (x-t*x^2) = ENNReal.ofReal (f (x-t*x^2)) from indicator_of_mem (hSet.mpr ht) _,
      lowerTailDeficitDensity, ite_eq_left ht, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),
      ← ENNReal.ofReal_mul hxx.le]
    congr 1
    ring
  · rw [show g (x-t*x^2) = 0 from indicator_of_notMem (fun h ↦ ht (hSet.mp h)) _,
      mul_zero, mul_zero, lowerTailDeficitDensity, ite_eq_right ht, ENNReal.ofReal_zero]

end NHBandPoisson
