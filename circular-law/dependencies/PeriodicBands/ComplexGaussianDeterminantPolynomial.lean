module

public import PeriodicBands.ComplexGaussianLawUniqueness
public import PeriodicBands.MatchingGaussianRowSampling
public import PeriodicBands.GaussianLinearLabelFeatures
public import PeriodicBands.GaussianDeterminantRowPolynomial

/-! # Affine determinants with arbitrary complex Gaussian entry laws have one real Gaussian group per row -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory EllipticLaw EllipticLaw.Section4
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

def complexGaussianDeterminantRowCoefficients {N : ℕ}
    (laws : Fin N → Fin N → CenteredUnitLaw) (b a : Matrix (Fin N) (Fin N) ℂ)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) : Option (Fin (N * 3)) → ℂ
  | none => b i (σ i)
  | some p => a i (σ i) * matchingComplexGaussianRowLabel (laws i) (σ i) (Pi.single p 1)

def complexGaussianDeterminantRowPolynomial {N : ℕ}
    (laws : Fin N → Fin N → CenteredUnitLaw) (b a : Matrix (Fin N) (Fin N) ℂ) :
    (Fin N → EuclideanSpace ℝ (Fin (N * 3))) → ℂ :=
  gaussianBlockPolynomial (fun _ : Fin N => N * 3) Finset.univ
    (fun σ : Equiv.Perm (Fin N) => ((Equiv.Perm.sign σ : ℤ) : ℂ))
    (complexGaussianDeterminantRowCoefficients laws b a)

theorem complex_gaussian_determinant_row_feature {N : ℕ}
    (laws : Fin N → Fin N → CenteredUnitLaw) (b a : Matrix (Fin N) (Fin N) ℂ)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) (x : EuclideanSpace ℝ (Fin (N * 3))) :
    (∑ p, complexGaussianDeterminantRowCoefficients laws b a σ i p * gaussianAffineFeature p x) =
      b i (σ i) + a i (σ i) * matchingComplexGaussianRowLabel (laws i) (σ i) (fun p => x p) := by
  rw [Fintype.sum_option]
  simp only [complexGaussianDeterminantRowCoefficients, gaussianAffineFeature, mul_one]
  rw [complex_real_linear_gaussian_basis_expansion, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  ring

theorem complex_gaussian_determinant_polynomial_eq_det {N : ℕ}
    (laws : Fin N → Fin N → CenteredUnitLaw) (b a : Matrix (Fin N) (Fin N) ℂ)
    (x : Fin N → EuclideanSpace ℝ (Fin (N * 3))) :
    complexGaussianDeterminantRowPolynomial laws b a x =
      Matrix.det (fun i j => b i j + a i j *
        matchingComplexGaussianArray laws (fun i p => x i p) i j) := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply']
  unfold complexGaussianDeterminantRowPolynomial gaussianBlockPolynomial finiteBlockPolynomial
    blockLinearCombination
  simp_rw [complex_gaussian_determinant_row_feature]
  rfl

theorem complex_gaussian_array_measurePreserving {n d : ℕ}
    (laws : Fin n → Fin d → CenteredUnitLaw) [∀ i j, IsGaussian (laws i j).law] :
    MeasurePreserving (matchingComplexGaussianArray laws)
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin (d * 3) => gaussianReal 0 1)))
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) := by
  have hLaw : (fun i => Measure.pi (fun j => (matchingComplexGaussianLaw (laws i j)).law)) =
      (fun i => Measure.pi (fun j => (laws i j).law)) := by
    funext i
    congr 1
    funext j
    exact matching_complex_gaussian_law_eq_self (laws i j)
  simpa only [hLaw] using matching_complex_gaussian_array_measurePreserving laws

end PeriodicBands
