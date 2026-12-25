module

public import PeriodicBands.GaussianVectorBlockLogIntegrable
public import PeriodicBands.GaussianVectorBlockResampling
public import EllipticLaw.Appendix.FiniteProductResamplingConcentration

/-! # Equation (C.10) for actual finite-dimensional Hilbert-valued Gaussian multiaffine block polynomials -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem gaussian_vector_multiaffine_log_concentration_C10 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ), 0 < N →
      ∀ (k : Fin N → ℕ) (α : Type*) [Fintype α] (κ : Type*) [Fintype κ]
      (S : Finset (Fin N)) (coeff : α → κ → ℂ)
      (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ),
      let μ := Measure.pi (fun i => stdGaussian (EuclideanSpace ℝ (Fin (k i))))
      let F := fun x => Real.log ‖gaussianVectorBlockPolynomial k S coeff a x‖
      (∀ t : ℝ, 0 ≤ t → μ.real {x | t ≤ |F x - ∫ y, F y ∂μ|} ≤
        2 * Real.exp (-c * min (t ^ 2 / N) t)) ∧
      Integrable (fun x => (F x - ∫ y, F y ∂μ) ^ 4) μ ∧
      (∫ x, (F x - ∫ y, F y ∂μ) ^ 4 ∂μ) ≤ C * (N : ℝ) ^ 2 := by
  obtain ⟨c, C, hc, hC, hConc⟩ := finite_product_concentration_of_resampling
    (1 / 8) (18 + Real.exp 1) (by norm_num) (by positivity)
  refine ⟨c, C, hc, hC, ?_⟩
  intro N hN k α _ κ _ S coeff a
  dsimp only
  exact hConc N hN (fun i => EuclideanSpace ℝ (Fin (k i)))
    (fun i => stdGaussian (EuclideanSpace ℝ (Fin (k i))))
    (fun x => Real.log ‖gaussianVectorBlockPolynomial k S coeff a x‖)
    (gaussian_vector_block_polynomial_continuous k S coeff a).measurable.norm.log
    (fun j x => gaussian_vector_block_prefix_log_integrable k S coeff a j x)
    (fun i x => gaussian_vector_block_log_resampling k S coeff a i x)

end PeriodicBands
