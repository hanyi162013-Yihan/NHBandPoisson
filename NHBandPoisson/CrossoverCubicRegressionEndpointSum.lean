module

public import NHBandPoisson.CrossoverCubicRegressionRandomWeight

/-! The endpoint and the contracted Gaussian sum may be dependent.
The summed first-moment estimate uses only their second moments. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

theorem integral_abs_scaled_sum_crossoverRegression_le
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (Y G : I → Ω → ℝ)
    (hY : ∀ t, MemLp (Y t) 2 μ) (hG : ∀ t, MemLp (G t) 2 μ)
    {W : ℝ} (hW : 0 < W) :
    (∫ z, |(∑ t, Y t z * G t z) / Real.sqrt W| ∂μ) ≤
      (((∑ t, ∫ z, (Y t z) ^ 2 ∂μ) + ∑ t, ∫ z, (G t z) ^ 2 ∂μ) / (2 * Real.sqrt W)) := by
  let s := Real.sqrt W
  have hI (t : I) : Integrable (fun z ↦ |Y t z * G t z / s|) μ :=
    (((hY t).integrable_mul (hG t)).div_const _).abs
  calc
    _ ≤ ∫ z, ∑ t, |Y t z * G t z / s| ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun z ↦ abs_nonneg _)
        (integrable_finsetSum _ fun t _ ↦ hI t)
      apply ae_of_all
      intro z
      change |(∑ t, Y t z * G t z) / s| ≤ ∑ t, |Y t z * G t z / s|
      rw [Finset.sum_div]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t, ∫ z, |Y t z * G t z / s| ∂μ := integral_finsetSum _ fun t _ ↦ hI t
    _ ≤ ∑ t, ((∫ z, (Y t z) ^ 2 ∂μ) + ∫ z, (G t z) ^ 2 ∂μ) / (2 * s) :=
      Finset.sum_le_sum fun t _ ↦ integral_abs_crossoverRegression_scaled_le μ (hY t) (hG t) hW
    _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib]

end NHBandPoisson
