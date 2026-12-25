module

public import PeriodicBands.GaussianVectorRefinedJensen
public import PeriodicBands.GaussianScalarLogBounds

/-! # Scalar Gaussian row polynomials inherit the checked concentration-to-Jensen bound -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

theorem gaussian_scalar_block_refined_jensen_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 0 < N → ∀ (k : Fin N → ℕ) (α : Type*) [Fintype α]
      (S : Finset (Fin N)) (coeff : α → ℂ) (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ)
      (x₀ : (i : Fin N) → EuclideanSpace ℝ (Fin (k i))),
      gaussianBlockPolynomial k S coeff a x₀ ≠ 0 →
      let μ := Measure.pi (fun i => stdGaussian (EuclideanSpace ℝ (Fin (k i))))
      let P := gaussianBlockPolynomial k S coeff a
      let Q := Real.log (∫ x, ‖P x‖ ^ 4 ∂μ) - 2 * Real.log (∫ x, ‖P x‖ ^ 2 ∂μ) + Real.log 8
      0 ≤ Real.log (∫ x, ‖P x‖ ^ 2 ∂μ) / 2 - ∫ x, Real.log ‖P x‖ ∂μ ∧
      Real.log (∫ x, ‖P x‖ ^ 2 ∂μ) / 2 - (∫ x, Real.log ‖P x‖ ∂μ) ≤
        Real.log 2 / 2 + Real.sqrt ((N : ℝ) * (Q / c)) + Q / c := by
  obtain ⟨c, hc, hBound⟩ := gaussian_vector_block_refined_jensen_gap
  refine ⟨c, hc, ?_⟩
  intro N hN k α _ S coeff a x₀ hx₀
  have hNonzero : gaussianVectorBlockPolynomial k S (fun r (_ : Unit) => coeff r) a x₀ ≠ 0 := by
    intro h
    apply hx₀
    exact congrArg (fun v : EuclideanSpace ℂ Unit => v ()) h
  have h := hBound N hN k α Unit S (fun r _ => coeff r) a x₀ hNonzero
  have hNorm (x : (i : Fin N) → EuclideanSpace ℝ (Fin (k i))) :
      ‖gaussianVectorBlockPolynomial k S (fun r (_ : Unit) => coeff r) a x‖ =
        ‖gaussianBlockPolynomial k S coeff a x‖ := complex_unit_vector_norm _
  simpa only [hNorm] using h

end PeriodicBands
