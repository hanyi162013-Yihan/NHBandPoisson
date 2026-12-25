module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # A fourth-scale exponential absolute moment controls the first two absolute moments -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

theorem absolute_moments_of_fourth_scale_exponential {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (hf : Measurable f)
    (hExp : Integrable (fun x => Real.exp (|f x| / 4)) μ) {B : ℝ}
    (hMean : (∫ x, Real.exp (|f x| / 4) ∂μ) ≤ B) :
    Integrable f μ ∧ Integrable (fun x => f x ^ 2) μ ∧
      (∫ x, |f x| ∂μ) ≤ 4 * B ∧ (∫ x, f x ^ 2 ∂μ) ≤ 32 * B := by
  have hFirst (x : Ω) : |f x| ≤ 4 * Real.exp (|f x| / 4) := by
    have h := Real.add_one_le_exp (|f x| / 4)
    linarith
  have hSquare (x : Ω) : f x ^ 2 ≤ 32 * Real.exp (|f x| / 4) := by
    have h := Real.pow_div_factorial_le_exp (|f x| / 4) (by positivity) 2
    norm_num at h
    nlinarith [sq_abs (f x)]
  have hInt : Integrable f μ := (hExp.const_mul 4).mono' hf.aestronglyMeasurable
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hFirst x))
  have hSqInt : Integrable (fun x => f x ^ 2) μ := (hExp.const_mul 32).mono_nonneg
    (hf.pow_const 2).aestronglyMeasurable (ae_of_all _ (fun x => sq_nonneg _)) (ae_of_all _ hSquare)
  refine ⟨hInt, hSqInt, ?_, ?_⟩
  · have h := integral_mono hInt.abs (hExp.const_mul 4) hFirst
    rw [integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hMean (by norm_num))
  · have h := integral_mono hSqInt (hExp.const_mul 32) hSquare
    rw [integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hMean (by norm_num))

end PeriodicBands
