module

public import NHBandPoisson.UniformLabelSelection
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Dividing an interval by its positive length sends restricted
Lebesgue measure to its length times the open unit uniform law. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem map_volume_openInterval_div {d : ℝ} (hd : 0 < d) :
    Measure.map (fun x : ℝ ↦ x/d) (volume.restrict (Ioo 0 d)) =
      ENNReal.ofReal d • openUnitUniform := by
  apply Measure.ext
  intro S hS
  have hf : Measurable (fun x : ℝ ↦ x/d) := measurable_id.div_const d
  rw [Measure.map_apply hf hS, Measure.restrict_apply (hf hS), Measure.smul_apply,
    openUnitUniform, Measure.restrict_apply hS, smul_eq_mul]
  have hSet : (fun x : ℝ ↦ x/d) ⁻¹' S ∩ Ioo 0 d =
      (fun x : ℝ ↦ x * d⁻¹) ⁻¹' (S ∩ Ioo 0 1) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioo, ← div_eq_mul_inv]
    rw [lt_div_iff₀ hd, div_lt_iff₀ hd, zero_mul, one_mul]
  rw [hSet, Real.volume_preimage_mul_right (inv_ne_zero hd.ne'), inv_inv, abs_of_pos hd]

end NHBandPoisson
