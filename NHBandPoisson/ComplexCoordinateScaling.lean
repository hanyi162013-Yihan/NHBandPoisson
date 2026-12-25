module

public import NHBandPoisson.ChartJacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Lebesgue scaling in complex coordinate charts. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem det_real_complexCoordinateScale (c : ℂ) :
    LinearMap.det ((c • (LinearMap.id : (I → ℂ) →ₗ[ℂ] (I → ℂ))).restrictScalars ℝ) =
      (‖c‖^2)^Fintype.card I := by
  rw [LinearMap.det_restrictScalars, LinearMap.det_smul, LinearMap.det_id, mul_one,
    map_pow, Algebra.norm_complex_eq, Module.finrank_pi]
  change Complex.normSq c ^ Fintype.card I = _
  rw [Complex.normSq_eq_norm_sq]

omit [DecidableEq I] in
theorem lintegral_complexCoordinateScale (c : ℂ) (hc : c ≠ 0)
    {f : (I → ℂ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x) =
      ENNReal.ofReal ((‖c‖^2)^Fintype.card I) * ∫⁻ x, f (c • x) := by
  let L := (c • (LinearMap.id : (I → ℂ) →ₗ[ℂ] (I → ℂ))).restrictScalars ℝ
  let d := (‖c‖^2)^Fintype.card I
  have hd : 0 < d := pow_pos (sq_pos_of_pos (norm_pos_iff.mpr hc)) _
  have hdet : L.det = d := det_real_complexCoordinateScale c
  have hm : Measurable (fun x : I → ℂ ↦ c • x) := by fun_prop
  have hMap : (volume : Measure (I → ℂ)).map (fun x ↦ c • x) =
      ENNReal.ofReal d⁻¹ • volume := by
    change volume.map L = _
    rw [map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdet]; exact hd.ne'),
      hdet, abs_inv, abs_of_pos hd]
  rw [← lintegral_map hf hm, hMap, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul hd.le, mul_inv_cancel₀ hd.ne', ENNReal.ofReal_one, one_mul]

end NHBandPoisson
