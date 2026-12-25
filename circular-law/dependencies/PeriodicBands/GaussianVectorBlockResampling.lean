module

public import PeriodicBands.GaussianVectorBlockPolynomial
public import PeriodicBands.GaussianAffineLogResampling

/-! # Actual Hilbert-valued Gaussian block polynomials satisfy the universal one-group log resampling moment -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

variable {N : ℕ} {α κ : Type*} [Fintype α] [Fintype κ]

theorem gaussian_vector_block_inactive_update (k : Fin N → ℕ) (S : Finset (Fin N))
    (c : α → κ → ℂ) (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ)
    (i : Fin N) (hi : i ∉ S) (x : (j : Fin N) → EuclideanSpace ℝ (Fin (k j)))
    (z : EuclideanSpace ℝ (Fin (k i))) :
    gaussianVectorBlockPolynomial k S c a (Function.update x i z) = gaussianVectorBlockPolynomial k S c a x := by
  ext h
  change gaussianBlockPolynomial k S (fun r => c r h) a (Function.update x i z) = _
  unfold gaussianBlockPolynomial finiteBlockPolynomial
  apply Finset.sum_congr rfl
  intro r hr
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j ≠ i := by rintro rfl; exact hi hj
  rw [Function.update_of_ne hji]

theorem gaussian_vector_block_log_resampling (k : Fin N → ℕ) (S : Finset (Fin N))
    (c : α → κ → ℂ) (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ)
    (i : Fin N) (x : (j : Fin N) → EuclideanSpace ℝ (Fin (k j))) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin (k i)))
    Integrable (fun p : EuclideanSpace ℝ (Fin (k i)) × EuclideanSpace ℝ (Fin (k i)) =>
      Real.exp ((1 / 8) * |Real.log ‖gaussianVectorBlockPolynomial k S c a (Function.update x i p.1)‖ -
        Real.log ‖gaussianVectorBlockPolynomial k S c a (Function.update x i p.2)‖|)) (μ.prod μ) ∧
      (∫ p : EuclideanSpace ℝ (Fin (k i)) × EuclideanSpace ℝ (Fin (k i)),
        Real.exp ((1 / 8) * |Real.log ‖gaussianVectorBlockPolynomial k S c a (Function.update x i p.1)‖ -
          Real.log ‖gaussianVectorBlockPolynomial k S c a (Function.update x i p.2)‖|) ∂μ.prod μ) ≤ 18 + Real.exp 1 := by
  classical
  dsimp only
  by_cases hi : i ∈ S
  · simp_rw [gaussian_vector_block_polynomial_slice k S c a i hi x, gaussian_slice_evaluation_affine]
    exact gaussian_affine_log_resampling _ _
  · simp_rw [gaussian_vector_block_inactive_update k S c a i hi x,
      sub_self, abs_zero, mul_zero, Real.exp_zero]
    refine ⟨integrable_const _, ?_⟩
    simp only [integral_const, probReal_univ, one_smul]
    linarith [Real.exp_pos 1]

end PeriodicBands
