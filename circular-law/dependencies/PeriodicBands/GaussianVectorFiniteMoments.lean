module

public import PeriodicBands.GaussianBlockFiniteMoments
public import PeriodicBands.GaussianVectorBlockPolynomial
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # Actual Hilbert-valued Gaussian multiaffine polynomials have every finite natural moment -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

theorem gaussian_vector_block_all_nat_memLp {N : ℕ} {α κ : Type*} [Fintype α] [Fintype κ]
    (k : Fin N → ℕ) (S : Finset (Fin N)) (c : α → κ → ℂ)
    (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ) (p : ℕ) :
    MemLp (gaussianVectorBlockPolynomial k S c a) (p : ℝ≥0∞)
      (Measure.pi (fun i => stdGaussian (EuclideanSpace ℝ (Fin (k i))))) := by
  apply MemLp.of_eval_piLp
  intro j
  exact gaussian_block_polynomial_all_nat_memLp k S (fun r => c r j) a p

theorem gaussian_vector_block_norm_four_integrable {N : ℕ} {α κ : Type*} [Fintype α] [Fintype κ]
    (k : Fin N → ℕ) (S : Finset (Fin N)) (c : α → κ → ℂ)
    (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ) :
    Integrable (fun x => ‖gaussianVectorBlockPolynomial k S c a x‖ ^ 4)
      (Measure.pi (fun i => stdGaussian (EuclideanSpace ℝ (Fin (k i))))) :=
  (gaussian_vector_block_all_nat_memLp k S c a 4).integrable_norm_pow (by norm_num)

end PeriodicBands
