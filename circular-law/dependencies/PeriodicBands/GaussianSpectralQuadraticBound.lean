module

public import PeriodicBands.GaussianDiagonalMoment
public import PeriodicBands.RealQuadraticEigenbasis
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import EllipticLaw.Appendix.IndependentCoordinateMaps

/-! # A trace-scale Gaussian quadratic exponential estimate

The actual standard Gaussian is represented in the orthonormal eigenbasis
of a positive contraction. Independent one-dimensional quadratic moments
then give exp(4 a Tr(H)) for 0 <= a <= 1/4.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators RealInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem realMatrixQuadratic_continuous {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ) :
    Continuous (realMatrixQuadratic H) := by
  change Continuous (fun x : EuclideanSpace ℝ ι => ⟪x, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) H x⟫)
  fun_prop

theorem gaussian_positive_contraction_quadratic_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (hIH : (1 - H).PosSemidef)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4) :
    Integrable (fun x => Real.exp (a * realMatrixQuadratic H x)) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      (∫ x, Real.exp (a * realMatrixQuadratic H x) ∂stdGaussian (EuclideanSpace ℝ ι)) ≤
        Real.exp (4 * a * H.trace) := by
  let b := hH.isHermitian.eigenvectorBasis
  have hCoeff0 (i : ι) : 0 ≤ a * hH.isHermitian.eigenvalues i :=
    mul_nonneg ha0 (real_positive_contraction_eigenvalues H hH hIH i).1
  have hCoeff (i : ι) : a * hH.isHermitian.eigenvalues i ≤ 1 / 4 :=
    ((mul_le_mul_of_nonneg_left (real_positive_contraction_eigenvalues H hH hIH i).2 ha0).trans_eq
      (mul_one a)).trans ha
  have hDiag := gaussian_diagonal_quadratic_bound (fun i => a * hH.isHermitian.eigenvalues i) hCoeff0 hCoeff
  have hMP : MeasurePreserving (fun y : ι → ℝ => ∑ i, y i • b i)
      (Measure.pi (fun _ : ι => gaussianReal 0 1)) (stdGaussian (EuclideanSpace ℝ ι)) :=
    ⟨by fun_prop, (stdGaussian_eq_map_pi_orthonormalBasis b).symm⟩
  have hMeas : AEStronglyMeasurable (fun x => Real.exp (a * realMatrixQuadratic H x))
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    (continuous_const.mul (realMatrixQuadratic_continuous H)).rexp.measurable.aestronglyMeasurable
  have hInt : Integrable (fun y : ι → ℝ => Real.exp (a * realMatrixQuadratic H (∑ i, y i • b i)))
      (Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
    simpa only [b, real_quadratic_in_eigenbasis, Finset.mul_sum, mul_assoc] using hDiag.1
  have hIntegral := EllipticLaw.integral_comp_measurePreserving hMP
    (g := fun x => Real.exp (a * realMatrixQuadratic H x)) hMeas
  have hTrace : H.trace = ∑ i, hH.isHermitian.eigenvalues i := by
    simpa using hH.isHermitian.trace_eq_sum_eigenvalues
  refine ⟨(hMP.integrable_comp hMeas).mp hInt, ?_⟩
  rw [← hIntegral]
  calc
    _ ≤ Real.exp (4 * ∑ i, a * hH.isHermitian.eigenvalues i) := by
      simpa only [b, real_quadratic_in_eigenbasis, Finset.mul_sum, mul_assoc] using hDiag.2
    _ = _ := by rw [← Finset.mul_sum, ← hTrace]; congr 1; ring

end PeriodicBands
