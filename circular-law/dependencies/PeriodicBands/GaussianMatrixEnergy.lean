module

public import PeriodicBands.GaussianSpectralQuadraticBound

/-! # Auxiliary Gaussian energy of an actual matrix

The Gram positive-contraction condition yields a trace/Frobenius-scale
exponential bound for the squared norm of the Gaussian image.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators RealInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem realMatrixQuadratic_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    realMatrixQuadratic (A.transpose * A) (WithLp.toLp 2 x) = ∑ i, (A *ᵥ x) i ^ 2 := by
  rw [realMatrixQuadratic, Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp]
  simp only [star_trivial]
  rw [dotProduct_comm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  simp only [dotProduct, pow_two]

theorem real_gram_trace_energy {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    (A.transpose * A).trace = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp only [pow_two]

theorem gaussian_matrix_energy_exponential_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hCap : (1 - A.transpose * A).PosSemidef)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4) :
    Integrable (fun x : ι → ℝ => Real.exp (a * ∑ i, (A *ᵥ x) i ^ 2))
        (Measure.pi (fun _ => gaussianReal 0 1)) ∧
      (∫ x : ι → ℝ, Real.exp (a * ∑ i, (A *ᵥ x) i ^ 2) ∂Measure.pi (fun _ => gaussianReal 0 1)) ≤
        Real.exp (4 * a * ∑ i, ∑ j, A i j ^ 2) := by
  have hPSD : (A.transpose * A).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self A
  have h := gaussian_positive_contraction_quadratic_bound (A.transpose * A) hPSD hCap ha0 ha
  have hMP : MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)
      (Measure.pi (fun _ : ι => gaussianReal 0 1)) (stdGaussian (EuclideanSpace ℝ ι)) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hMeas : AEStronglyMeasurable (fun x => Real.exp (a * realMatrixQuadratic (A.transpose * A) x))
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    (continuous_const.mul (realMatrixQuadratic_continuous (A.transpose * A))).rexp.measurable.aestronglyMeasurable
  have hInt := hMP.integrable_comp_of_integrable h.1
  have hIntegral := EllipticLaw.integral_comp_measurePreserving hMP hMeas
  have hBound := hIntegral.trans_le h.2
  simpa only [Function.comp_def, realMatrixQuadratic_gram, real_gram_trace_energy] using And.intro hInt hBound

end PeriodicBands
