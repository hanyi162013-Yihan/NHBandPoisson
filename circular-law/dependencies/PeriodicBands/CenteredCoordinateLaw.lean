module

public import PeriodicBands.SelectedComponentVariance

/-! # Centering bounded real laws on their actual pushforward measures -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

def centeredCoordinateLaw (μ : Measure ℝ) : Measure ℝ :=
  Measure.map (fun x : ℝ => x - ∫ y, y ∂μ) μ

instance centeredCoordinateLaw_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (centeredCoordinateLaw μ) := by
  unfold centeredCoordinateLaw
  exact Measure.isProbabilityMeasure_map_iff (by fun_prop) |>.mpr inferInstance

theorem centerCoordinate_measurePreserving (μ : Measure ℝ) :
    MeasurePreserving (fun x : ℝ => x - ∫ y, y ∂μ) μ (centeredCoordinateLaw μ) :=
  ⟨by fun_prop, rfl⟩

theorem bounded_coordinate_mean_abs_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {B : ℝ} (hBound : ∀ᵐ x ∂μ, |x| ≤ B) : |∫ x, x ∂μ| ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x : ℝ => x) (C := B) (by simpa only [Real.norm_eq_abs] using hBound)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h

theorem centeredCoordinateLaw_bounded (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {B : ℝ} (hBound : ∀ᵐ x ∂μ, |x| ≤ B) :
    ∀ᵐ x ∂centeredCoordinateLaw μ, |x| ≤ 2 * B := by
  apply (ae_map_iff (by fun_prop : AEMeasurable (fun x : ℝ => x - ∫ y, y ∂μ) μ)
    (by apply measurableSet_le <;> fun_prop : MeasurableSet {x : ℝ | |x| ≤ 2 * B})).mpr
  have hMean := bounded_coordinate_mean_abs_le μ hBound
  filter_upwards [hBound] with x hx
  exact (abs_sub x (∫ y, y ∂μ)).trans (by linarith)

theorem centeredCoordinateLaw_mean_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hInt : Integrable (fun x : ℝ => x) μ) :
    (∫ x : ℝ, x ∂centeredCoordinateLaw μ) = 0 := by
  have h := EllipticLaw.integral_comp_measurePreserving (centerCoordinate_measurePreserving μ)
    (g := fun x : ℝ => x) (by fun_prop)
  rw [← h]
  rw [integral_sub hInt (integrable_const _)]
  simp

theorem centeredCoordinateLaw_second_moment (μ : Measure ℝ) :
    (∫ x : ℝ, x ^ 2 ∂centeredCoordinateLaw μ) = ProbabilityTheory.variance (fun x : ℝ => x) μ := by
  have h := EllipticLaw.integral_comp_measurePreserving (centerCoordinate_measurePreserving μ)
    (g := fun x : ℝ => x ^ 2) (by fun_prop)
  rw [← h, ProbabilityTheory.variance_eq_integral (by fun_prop)]

end PeriodicBands
