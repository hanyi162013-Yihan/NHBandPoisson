module

public import NHBandPoisson.GaussianPencilDisintegration
public import NHBandPoisson.GaussianAffineRootCount

/-! Compare the expected regular-root count of a Gaussian pencil to the
physical Gaussian row given its pin. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- A measurable simple-root statistic that becomes an affine root count
after pin regression satisfies the physical-to-pencil comparison. -/
theorem gaussianPencil_controls_expected_regularRootCount {σ : ℝ≥0} (hσ : 0 < σ)
    (b : J → ℂ) (hb : ∃ j, b j ≠ 0) (z : ℂ)
    (a : ℂ → J → ℂ) (m : ℂ → ℂ)
    (ha : ∀ j, AnalyticOnNhd ℂ (fun w ↦ a w j) univ) (hm : AnalyticOnNhd ℂ m univ)
    (u : ℂ) (r : ℝ) (i : J)
    {H : ℂ × (J → ℂ) → ℝ≥0∞} (hH : Measurable H)
    (hCount : ∀ (c : ℂ) (x : J → ℂ),
      H (c,gaussianRowAtAction b (c*z) x) = gaussianAffineRegularRootCount a m c u r i x) :
    let μ := Measure.pi (fun _ : J ↦ circularGaussian σ)
    ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / (2 * (gaussianRowActionVariance σ b : ℝ)))) *
      (∫⁻ x, H (1,gaussianRowAtAction b z x) ∂μ) ≤
        4 * ∫⁻ q, H (gaussianPencilRow b z q) ∂μ.prod μ := by
  intro μ
  let ν := circularGaussian (gaussianRowActionVariance σ b)
  let Q : ℝ≥0∞ := ∫⁻ x, gaussianAffineRegularRootCount a m 1 u r i x ∂μ
  let P (v : ℂ × ℂ) := ∫⁻ x, gaussianAffineRegularRootCount a m (pencilRowCoeff z v) u r i x ∂μ
  have hQ : (∫⁻ x, H (1,gaussianRowAtAction b z x) ∂μ) = Q :=
    lintegral_congr fun x ↦ by simpa only [one_mul] using hCount 1 x
  have hRaw := lintegral_gaussianPencilRow hσ b hb z hH
  change (∫⁻ q, H (gaussianPencilRow b z q) ∂μ.prod μ) =
    (∫⁻ v : ℂ × ℂ, ∫⁻ x, H (pencilRowCoeff z v,
      gaussianRowAtAction b (pencilRowCoeff z v * z) x) ∂μ ∂ν.prod ν) at hRaw
  rw [hQ,hRaw]
  simp_rw [hCount]
  change _ ≤ 4 * ∫⁻ v, P v ∂ν.prod ν
  apply gaussianPencil_absorbs_physical_weight (gaussianRowActionVariance_pos hσ hb) z Q P
  intro v hv
  obtain ⟨hc₁,hc₂⟩ := pencilRowNorm_gate_bounds hv
  exact half_physical_gaussianAffineRegularRootCount_le hσ a m ha hm (pencilRowCoeff z v) u r i hc₁ hc₂

end NHBandPoisson
