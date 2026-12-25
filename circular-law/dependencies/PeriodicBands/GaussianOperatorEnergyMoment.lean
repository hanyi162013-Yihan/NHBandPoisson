module

public import PeriodicBands.GaussianAffineOperatorLaplace
public import PeriodicBands.StandardGaussianRealEntry

/-! # The actual Gaussian image energy and affine second moment equal the coefficient energy -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators RealInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem gaussian_operator_energy_moment (B : EuclideanSpace ℝ ι →L[ℝ] E) :
    Integrable (fun x => ‖B x‖ ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      (∫ x, ‖B x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)) = gaussianOperatorEnergy B := by
  let H := realOperatorGram B
  have hH := real_operator_gram_posSemidef B
  let b := hH.isHermitian.eigenvectorBasis
  let μ := Measure.pi (fun _ : ι => gaussianReal 0 1)
  have hOne (i : ι) : Integrable (fun y : ι → ℝ => y i ^ 2) μ := by
    exact (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp_of_integrable
      standardGaussianRealEntryLaw.square_integrable
  have hMean (i : ι) : (∫ y : ι → ℝ, y i ^ 2 ∂μ) = 1 := by
    have h := EllipticLaw.integral_comp_measurePreserving
      (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i) (g := fun t : ℝ => t ^ 2) (by fun_prop)
    exact h.trans standardGaussianRealEntryLaw.variance
  have hMP : MeasurePreserving (fun y : ι → ℝ => ∑ i, y i • b i) μ
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    ⟨by fun_prop, (stdGaussian_eq_map_pi_orthonormalBasis b).symm⟩
  have hCoord (y : ι → ℝ) : ‖B (∑ i, y i • b i)‖ ^ 2 =
      ∑ i, hH.isHermitian.eigenvalues i * y i ^ 2 := by
    rw [← real_operator_gram_energy B, real_quadratic_in_eigenbasis]
  have hPi : Integrable (fun y : ι → ℝ => ‖B (∑ i, y i • b i)‖ ^ 2) μ := by
    simp_rw [hCoord]
    exact integrable_finsetSum Finset.univ (fun i _ => (hOne i).const_mul _)
  have hInt : Integrable (fun x => ‖B x‖ ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) :=
    (hMP.integrable_comp (by fun_prop)).mp hPi
  refine ⟨hInt, ?_⟩
  rw [← EllipticLaw.integral_comp_measurePreserving hMP (g := fun x => ‖B x‖ ^ 2) (by fun_prop)]
  simp_rw [hCoord]
  rw [integral_finsetSum _ (fun i _ => (hOne i).const_mul _)]
  simp_rw [integral_const_mul, hMean, mul_one]
  have hTrace : (realOperatorGram B).trace = ∑ i, hH.isHermitian.eigenvalues i := by
    simpa using hH.isHermitian.trace_eq_sum_eigenvalues
  rw [← hTrace, real_operator_gram_trace]
  rfl

theorem gaussian_affine_operator_energy_moment (B : EuclideanSpace ℝ ι →L[ℝ] E) (u : E) :
    Integrable (fun x => ‖u + B x‖ ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      (∫ x, ‖u + B x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)) = ‖u‖ ^ 2 + gaussianOperatorEnergy B := by
  let L : StrongDual ℝ (EuclideanSpace ℝ ι) := (innerSL ℝ u).comp B
  have hCross : Integrable (fun x => ⟪u, B x⟫) (stdGaussian (EuclideanSpace ℝ ι)) :=
    IsGaussian.integrable_dual _ L
  have hCrossMean : (∫ x, ⟪u, B x⟫ ∂stdGaussian (EuclideanSpace ℝ ι)) = 0 :=
    integral_strongDual_stdGaussian L
  have hB := gaussian_operator_energy_moment B
  simp_rw [norm_add_sq_real]
  refine ⟨((integrable_const (‖u‖ ^ 2)).add (hCross.const_mul 2)).add hB.1, ?_⟩
  rw [integral_add (f := fun x : EuclideanSpace ℝ ι => ‖u‖ ^ 2 + 2 * ⟪u, B x⟫)
      (g := fun x => ‖B x‖ ^ 2) ((integrable_const _).add (hCross.const_mul 2)) hB.1,
    integral_add (f := fun _ : EuclideanSpace ℝ ι => ‖u‖ ^ 2)
      (g := fun x => 2 * ⟪u, B x⟫) (integrable_const _) (hCross.const_mul 2),
    integral_const, integral_const_mul, hCrossMean, hB.2]
  simp

end PeriodicBands
