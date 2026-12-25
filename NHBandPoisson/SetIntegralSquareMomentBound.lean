module

public import NHBandPoisson.SquareMomentComparison

/-! A square moment controls a restricted first moment through the
square root of the event probability. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

theorem setIntegral_le_sqrt_integral_sq_mul_sqrt_measureReal
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {F : X → ℝ} (hF : MemLp F 2 μ) {S : Set X} (hS : MeasurableSet S) :
    (∫ x in S, F x ∂μ) ≤ Real.sqrt (∫ x, (F x)^2 ∂μ)*Real.sqrt (μ.real S) := by
  let I := S.indicator (1 : X → ℝ)
  have hI : Measurable I := measurable_const.indicator hS
  have hI' (x : X) : (I x)^2 = I x := by
    unfold I
    by_cases hx : x ∈ S <;> simp [hx]
  have hI₂ : Integrable (fun x ↦ (I x)^2) μ := by
    simp_rw [hI']
    exact (integrable_const (1:ℝ)).indicator hS
  have hIp := (memLp_two_iff_integrable_sq hI.aestronglyMeasurable).mpr hI₂
  have h := integral_mul_norm_le_sqrt_integral_sq hF hIp
  have hIeq : (∫ x, (I x)^2 ∂μ) = μ.real S := by
    simp_rw [hI']
    unfold I
    rw [integral_indicator hS]
    exact setIntegral_one_eq_measureReal
  rw [hIeq] at h
  have hE : (fun x ↦ F x*I x) = S.indicator F := by
    funext x
    unfold I
    by_cases hx : x ∈ S <;> simp [hx]
  rw [← integral_indicator hS,← hE]
  refine (integral_mono (hF.integrable_mul hIp) (hF.norm.integrable_mul hIp.norm) ?_).trans h
  intro x
  change F x*I x ≤ ‖F x‖*‖I x‖
  have hx : 0 ≤ I x := by unfold I; by_cases h : x ∈ S <;> simp [h]
  rw [Real.norm_of_nonneg hx,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) hx

end NHBandPoisson
