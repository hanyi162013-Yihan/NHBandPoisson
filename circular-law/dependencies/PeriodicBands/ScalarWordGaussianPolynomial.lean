module

public import PeriodicBands.ScalarWordMinorMultilinear
public import PeriodicBands.GaussianAugmentedMultilinear
public import PeriodicBands.GaussianVectorBlockPolynomial

/-! # An explicit actual Gaussian block-polynomial vector represents the cleared recurrence word energy -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra Set.powersetCard
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def scalarWordGaussianCoefficients {w n m r : ℕ}
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (z : ℂ)
    (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r)) :
    (Fin n → Option (Fin (2 * w + 1))) →
      (Set.powersetCard (Fin (2 * w)) m × Set.powersetCard (Fin (2 * w)) r) → ℂ :=
  fun f IJ => scalarWordMinorMultilinearForm θ z e IJ.1 IJ.2 (fun i => Pi.single (f i) 1)

def scalarWordGaussianFeatureCoefficients (w n : ℕ) :
    (Fin n → Option (Fin (2 * w + 1))) → Fin n → Option (Fin (2 * w + 1)) → ℂ :=
  fun f i j => if j = f i then 1 else 0

def scalarWordGaussianPolynomial {w n m r : ℕ}
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (z : ℂ)
    (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r)) :=
  gaussianVectorBlockPolynomial (fun _ : Fin n => 2 * w + 1) Finset.univ
    (scalarWordGaussianCoefficients θ z e) (scalarWordGaussianFeatureCoefficients w n)

theorem scalar_word_gaussian_polynomial_apply {w n m r : ℕ}
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (z : ℂ)
    (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r))
    (x : Fin n → EuclideanSpace ℝ (Fin (2 * w + 1)))
    (IJ : Set.powersetCard (Fin (2 * w)) m × Set.powersetCard (Fin (2 * w)) r) :
    scalarWordGaussianPolynomial θ z e x IJ =
      scalarWordMinorPolynomial (originalRectangularNoise θ (fun i j => x i j)) z e IJ.1 IJ.2 := by
  change gaussianBlockPolynomial (fun _ : Fin n => 2 * w + 1) Finset.univ
    (fun f => scalarWordGaussianCoefficients θ z e f IJ) (scalarWordGaussianFeatureCoefficients w n) x = _
  dsimp only [scalarWordGaussianCoefficients]
  unfold scalarWordGaussianFeatureCoefficients
  rw [← gaussian_augmented_multilinear_polynomial_representation
    (fun _ : Fin n => 2 * w + 1) (scalarWordMinorMultilinearForm θ z e IJ.1 IJ.2) x]
  convert scalar_word_minor_multilinear_evaluation θ z e IJ.1 IJ.2 (fun i j => x i j) using 1
  congr 1
  funext i j
  cases j <;> rfl

theorem scalar_word_gaussian_polynomial_energy {w n m r : ℕ} (hw : 0 < w)
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (z : ℂ)
    (h : r + m = Fintype.card (Fin (2 * w)))
    (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r))
    (x : Fin n → EuclideanSpace ℝ (Fin (2 * w + 1)))
    (hβ : ∀ t, originalRectangularNoise θ (fun i j => x i j) t ⟨2 * w, by omega⟩ ≠ 0) :
    ‖scalarWordGaussianPolynomial θ z e x‖ ^ 2 =
      EllipticLaw.matrixFrobeniusSq (scalarClearedWordPrefix
        (scalarFiniteRowAt (originalRectangularNoise θ (fun i j => x i j))) z r n) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [scalar_word_gaussian_polynomial_apply]
  rw [Fintype.sum_prod_type]
  exact scalar_word_minor_polynomial_energy hw _ z hβ h e

end PeriodicBands
