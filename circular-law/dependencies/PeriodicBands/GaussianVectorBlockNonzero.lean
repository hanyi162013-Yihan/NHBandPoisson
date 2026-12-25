module

public import PeriodicBands.GaussianVectorBlockPolynomial

/-! # A nonzero actual Hilbert-valued Gaussian multiaffine polynomial is nonzero almost surely -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

theorem gaussian_vector_block_nonzero_ae {N : ℕ} {α κ : Type*} [Fintype α] [Fintype κ]
    (k : Fin N → ℕ) (S : Finset (Fin N)) (c : α → κ → ℂ)
    (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ)
    (x₀ : (i : Fin N) → EuclideanSpace ℝ (Fin (k i)))
    (hNonzero : gaussianVectorBlockPolynomial k S c a x₀ ≠ 0) :
    ∀ᵐ x ∂Measure.pi (fun i => stdGaussian (EuclideanSpace ℝ (Fin (k i)))),
      gaussianVectorBlockPolynomial k S c a x ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, gaussianBlockPolynomial k S (fun r => c r j) a x₀ ≠ 0 := by
    by_contra! h
    apply hNonzero
    ext j
    exact h j
  have h := (finiteBlockPolynomial_log_integrable
    (fun i => stdGaussian (EuclideanSpace ℝ (Fin (k i)))) (fun _ => gaussianAffineFeature)
    (fun _ => gaussianPolynomialBlockSystem) S (fun r => c r j) a x₀ hj).1
  filter_upwards [h] with x hx
  intro hz
  apply hx
  exact congrArg (fun v : EuclideanSpace ℂ κ => v j) hz

end PeriodicBands
