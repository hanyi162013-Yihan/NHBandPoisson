module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.Prod

/-! The circular-law identity used for the total mass of the row marks. -/

@[expose] public section

open Complex MeasureTheory
open scoped Interval

namespace NHBandPoisson

/-- The angular average of the ratio is the indicator that the circle encloses
the prescribed pole. -/
theorem circleAverage_ratio (z : ℂ) {r : ℝ} (hr : 0 < r) (hz : ‖z‖ ≠ r) :
    Real.circleAverage (fun w : ℂ ↦ w / (w - z)) 0 r =
      if ‖z‖ < r then 1 else 0 := by
  rw [Real.circleAverage_eq_circleIntegral hr.ne']
  have hCircle : circleIntegral (fun w : ℂ ↦ (w - 0)⁻¹ • (w / (w - z))) 0 r =
      circleIntegral (fun w : ℂ ↦ (w - z)⁻¹) 0 r := by
    apply circleIntegral.integral_congr hr.le
    intro w hw
    have hn : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
    have hw₀ : w ≠ 0 := fun h ↦ hr.ne' (by simpa [h] using hn.symm)
    simp only [sub_zero, smul_eq_mul, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hw₀, one_mul]
  rw [hCircle]
  by_cases h : ‖z‖ < r
  · rw [ite_eq_left h, circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.mpr h), smul_eq_mul]
    exact inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  · rw [ite_eq_right h]
    have hOut : r < ‖z‖ := lt_of_le_of_ne (le_of_not_gt h) hz.symm
    have hne (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) r) : w - z ≠ 0 :=
      sub_ne_zero.mpr (fun hEq ↦ hOut.not_ge (hEq ▸ (mem_closedBall_zero_iff.mp hw)))
    have hc : ContinuousOn (fun w : ℂ ↦ (w - z)⁻¹) (Metric.closedBall 0 r) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hne
    have hd : ∀ w ∈ Metric.ball (0 : ℂ) r \ (∅ : Set ℂ),
        DifferentiableAt ℂ (fun v : ℂ ↦ (v - z)⁻¹) w := by
      intro w hw
      exact (differentiableAt_id.sub_const z).inv (hne w (Metric.ball_subset_closedBall hw.1))
    rw [Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le Set.countable_empty hc hd,
      smul_zero]

/-- Rotation by a prescribed angle. -/
noncomputable def rotateComplex (θ : ℝ) (w : ℂ) : ℂ := w * Complex.exp ((θ : ℂ) * I)

theorem continuous_rotateComplex (θ : ℝ) : Continuous (rotateComplex θ) :=
  continuous_id.mul continuous_const

/-- The angular-integral representation based at a chosen point of the circle. -/
theorem circleAverage_eq_integral_rotateComplex (F : ℂ → ℂ) (w : ℂ) :
    Real.circleAverage F 0 ‖w‖ =
      (2 * Real.pi)⁻¹ • ∫ θ in 0..2 * Real.pi, F (rotateComplex θ w) := by
  rw [Real.circleAverage_eq_integral_add w.arg]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  change F (circleMap 0 ‖w‖ (θ + w.arg)) = F (rotateComplex θ w)
  congr 1
  rw [add_comm θ, ← mul_one ‖w‖, ← circleMap_zero_mul]
  unfold rotateComplex
  simp only [circleMap_zero, Complex.ofReal_one, one_mul, norm_mul_exp_arg_mul_I]

private theorem integral_eq_integral_circleAverage {μ : Measure ℂ} [IsFiniteMeasure μ]
    {F : ℂ → ℂ} (hF : Measurable F) (hInt : Integrable F μ)
    (hRot : ∀ θ, μ.map (rotateComplex θ) = μ) :
    (∫ w, F w ∂μ) = ∫ w, Real.circleAverage F 0 ‖w‖ ∂μ := by
  let τ := (volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi))
  let G (p : ℝ × ℂ) := F (rotateComplex p.1 p.2)
  have hτ : IsFiniteMeasure τ := ⟨by
    unfold τ
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hGM : Measurable G := by
    apply hF.comp
    unfold rotateComplex
    fun_prop
  have hM (θ : ℝ) : Measurable (rotateComplex θ) := (continuous_rotateComplex θ).measurable
  have hGi (θ : ℝ) : Integrable (fun w ↦ F (rotateComplex θ w)) μ := by
    have h := hInt
    rw [← hRot θ] at h
    exact (integrable_map_measure hF.aestronglyMeasurable (hM θ).aemeasurable).mp h
  have hNorm (θ : ℝ) : (∫ w, ‖F (rotateComplex θ w)‖ ∂μ) = ∫ w, ‖F w‖ ∂μ := by
    rw [← integral_map (hM θ).aemeasurable hF.norm.aestronglyMeasurable, hRot θ]
  have hGInt : Integrable G (τ.prod μ) := by
    refine (integrable_prod_iff hGM.aestronglyMeasurable).mpr ⟨ae_of_all _ hGi, ?_⟩
    change Integrable (fun θ ↦ ∫ w, ‖F (rotateComplex θ w)‖ ∂μ) τ
    simp_rw [hNorm]
    exact integrable_const _
  have hInv (θ : ℝ) : (∫ w, F (rotateComplex θ w) ∂μ) = ∫ w, F w ∂μ := by
    rw [← integral_map (hM θ).aemeasurable hF.aestronglyMeasurable, hRot θ]
  have ht : τ.real Set.univ = 2 * Real.pi := by
    rw [measureReal_restrict_apply_univ, measureReal_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal Real.two_pi_pos.le]
  simp_rw [circleAverage_eq_integral_rotateComplex, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [integral_smul]
  change (∫ w, F w ∂μ) = (2 * Real.pi)⁻¹ • ∫ w, ∫ θ, G (θ,w) ∂τ ∂μ
  rw [← integral_prod_symm G hGInt, integral_prod G hGInt]
  change _ = (2 * Real.pi)⁻¹ • ∫ θ, (∫ w, F (rotateComplex θ w) ∂μ) ∂τ
  simp_rw [hInv, integral_const, ht, smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]

/-- The ratio expectation is the mass strictly beyond the radius of the pole.
This is the radial identity in (3.5). -/
theorem integral_ratio_circular {μ : Measure ℂ} [IsFiniteMeasure μ] (z : ℂ)
    (hRot : ∀ θ, μ.map (rotateComplex θ) = μ)
    (hSphere : ∀ᵐ w ∂μ, ‖w‖ ≠ ‖z‖)
    (hInt : Integrable (fun w : ℂ ↦ w / (w - z)) μ) :
    (∫ w, w / (w - z) ∂μ) = (μ.real {w : ℂ | ‖z‖ < ‖w‖} : ℂ) := by
  let S : Set ℂ := {w | ‖z‖ < ‖w‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_norm.measurable
  have hF : Measurable (fun w : ℂ ↦ w / (w - z)) := measurable_id.div (measurable_id.sub_const _)
  rw [integral_eq_integral_circleAverage hF hInt hRot]
  have h : ∀ᵐ w ∂μ, Real.circleAverage (fun w : ℂ ↦ w / (w - z)) 0 ‖w‖ =
      S.indicator (fun _ ↦ (1 : ℂ)) w := by
    filter_upwards [hSphere] with w hw
    by_cases hw₀ : w = 0
    · subst w
      simp [S, not_lt_of_ge (norm_nonneg z)]
    · rw [circleAverage_ratio z (norm_pos_iff.mpr hw₀) hw.symm]
      rfl
  rw [integral_congr_ae h, integral_indicator hS, integral_const, measureReal_restrict_apply_univ,
    Complex.real_smul, mul_one]

end NHBandPoisson
