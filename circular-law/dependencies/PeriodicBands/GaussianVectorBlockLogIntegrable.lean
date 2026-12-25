module

public import PeriodicBands.GaussianMultiaffineLogBounds
public import PeriodicBands.GaussianVectorBlockFreezing

/-! # Hilbert-valued Gaussian multiaffine log norms remain integrable after every actual fixed prefix -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

variable {N : ℕ} {α κ : Type*} [Fintype α] [Fintype κ]

theorem gaussian_vector_block_log_integrable (k : Fin N → ℕ) (S : Finset (Fin N))
    (c : α → κ → ℂ) (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ) :
    Integrable (fun x => Real.log ‖gaussianVectorBlockPolynomial k S c a x‖)
      (Measure.pi (fun i => stdGaussian (EuclideanSpace ℝ (Fin (k i))))) :=
  (gaussian_multiaffine_vector_log_bounds_C9 k a S κ c).log_integrable

theorem gaussian_vector_block_frozen_log_integrable (k : Fin N → ℕ) (S T : Finset (Fin N))
    (c : α → κ → ℂ) (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ)
    (x : (i : Fin N) → EuclideanSpace ℝ (Fin (k i))) :
    Integrable (fun y => Real.log ‖gaussianVectorBlockPolynomial k S c a (freezeCoordinates T x y)‖)
      (Measure.pi (fun i => stdGaussian (EuclideanSpace ℝ (Fin (k i))))) := by
  simp_rw [gaussian_vector_block_polynomial_freeze]
  exact gaussian_vector_block_log_integrable k _ _ a

theorem gaussian_vector_block_prefix_log_integrable (k : Fin N → ℕ) (S : Finset (Fin N))
    (c : α → κ → ℂ) (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ)
    (j : ℕ) (x : (i : Fin N) → EuclideanSpace ℝ (Fin (k i))) :
    Integrable (fun y => Real.log ‖gaussianVectorBlockPolynomial k S c a (fixedPrefix j x y)‖)
      (Measure.pi (fun i => stdGaussian (EuclideanSpace ℝ (Fin (k i))))) := by
  simp_rw [gaussian_group_fixedPrefix_eq_freeze k j x]
  exact gaussian_vector_block_frozen_log_integrable k S _ c a x

end PeriodicBands
