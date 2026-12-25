module

public import EllipticLaw.Appendix.IntegralSquareConvergence

/-! # Sharp accumulation of square-moment budgets by the actual L2 triangle inequality -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

theorem square_moment_add_scaled_budget {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f g : Ω → ℝ) (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ)
    {K s : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s)
    (hfMean : (∫ x, f x ^ 2 ∂μ) ≤ K) (hgMean : (∫ x, g x ^ 2 ∂μ) ≤ K * s ^ 2) :
    Integrable (fun x => (f x + g x) ^ 2) μ ∧
      (∫ x, (f x + g x) ^ 2 ∂μ) ≤ K * (s + 1) ^ 2 := by
  have hLp := ((memLp_two_iff_integrable_sq hf).mpr hf2).add ((memLp_two_iff_integrable_sq hg).mpr hg2)
  have hSum : Integrable (fun x => (f x + g x) ^ 2) μ :=
    (memLp_two_iff_integrable_sq (hf.add hg)).mp hLp
  have hTri : eLpNorm (fun x => f x + g x) 2 μ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ :=
    eLpNorm_add_le (by norm_num)
  rw [EllipticLaw.eLpNorm_two_eq_sqrt_integral_square μ (fun x => f x + g x) (hf.add hg) hSum,
    EllipticLaw.eLpNorm_two_eq_sqrt_integral_square μ f hf hf2,
    EllipticLaw.eLpNorm_two_eq_sqrt_integral_square μ g hg hg2,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)] at hTri
  have hRoot := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hTri
  have hFRoot := Real.sqrt_le_sqrt hfMean
  have hGRoot := Real.sqrt_le_sqrt hgMean
  rw [Real.sqrt_mul hK, Real.sqrt_sq hs] at hGRoot
  have hBound : Real.sqrt (∫ x, (f x + g x) ^ 2 ∂μ) ≤ Real.sqrt K * (s + 1) := by
    nlinarith
  have hSquared := pow_le_pow_left₀ (Real.sqrt_nonneg _) hBound 2
  rw [Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg (f x + g x))),
    mul_pow, Real.sq_sqrt hK] at hSquared
  exact ⟨hSum, hSquared⟩

end PeriodicBands
