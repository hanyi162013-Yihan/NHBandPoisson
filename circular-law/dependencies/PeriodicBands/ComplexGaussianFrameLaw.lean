module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PeriodicBands.EuclideanMatrixAlgebra

/-! # Actual independent complex Gaussian frames and their unitary-invariant original law -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

def standardComplexGaussian (d : ℕ) : Measure (EuclideanSpace ℂ (Fin d)) :=
  stdGaussian (EuclideanSpace ℂ (Fin d))

instance standardComplexGaussian_probability (d : ℕ) : IsProbabilityMeasure (standardComplexGaussian d) :=
  inferInstanceAs (IsProbabilityMeasure (stdGaussian (EuclideanSpace ℂ (Fin d))))

def complexFrameColumnEquiv (d r : ℕ) :
    (Fin r → EuclideanSpace ℂ (Fin d)) ≃ᵐ Matrix (Fin d) (Fin r) ℂ where
  toFun x i j := x j i
  invFun M j := WithLp.toLp 2 (fun i => M i j)
  left_inv x := by ext j i; rfl
  right_inv M := by ext i j; rfl
  measurable_toFun := by
    change Measurable (fun x : Fin r → EuclideanSpace ℂ (Fin d) => fun i j => x j i)
    fun_prop
  measurable_invFun := by
    change Measurable (fun M : Matrix (Fin d) (Fin r) ℂ => fun j => WithLp.toLp 2 (fun i => M i j))
    fun_prop

def complexGaussianMatrixLaw (d r : ℕ) : Measure (Matrix (Fin d) (Fin r) ℂ) :=
  Measure.map (complexFrameColumnEquiv d r) (Measure.pi (fun _ : Fin r => standardComplexGaussian d))

instance complexGaussianMatrixLaw_probability (d r : ℕ) : IsProbabilityMeasure (complexGaussianMatrixLaw d r) :=
  (Measure.isProbabilityMeasure_map_iff (complexFrameColumnEquiv d r).measurable.aemeasurable).mpr inferInstance

theorem complex_frame_columns_measurePreserving (d r : ℕ) :
    MeasurePreserving (complexFrameColumnEquiv d r) (Measure.pi (fun _ : Fin r => standardComplexGaussian d))
      (complexGaussianMatrixLaw d r) := ⟨(complexFrameColumnEquiv d r).measurable, rfl⟩

theorem standard_complex_gaussian_unitary_measurePreserving {d : ℕ}
    (U : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) :
    MeasurePreserving U (standardComplexGaussian d) (standardComplexGaussian d) := by
  let V : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d) :=
    { U.toLinearEquiv.restrictScalars ℝ with norm_map' := U.norm_map }
  exact ⟨U.continuous.measurable, stdGaussian_map V⟩

def complexGaussianLeftAction {d r : ℕ}
    (U : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d))
    (M : Matrix (Fin d) (Fin r) ℂ) : Matrix (Fin d) (Fin r) ℂ :=
  complexFrameColumnEquiv d r (fun j => U ((complexFrameColumnEquiv d r).symm M j))

theorem complex_gaussian_matrix_left_action_measurePreserving {d r : ℕ}
    (U : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) :
    MeasurePreserving (complexGaussianLeftAction (r := r) U) (complexGaussianMatrixLaw d r) (complexGaussianMatrixLaw d r) := by
  have hE := complex_frame_columns_measurePreserving d r
  have hColumns := measurePreserving_pi (fun _ : Fin r => standardComplexGaussian d)
    (fun _ : Fin r => standardComplexGaussian d) (fun _ => standard_complex_gaussian_unitary_measurePreserving U)
  exact hE.comp (hColumns.comp (MeasurePreserving.symm (complexFrameColumnEquiv d r) hE))

end PeriodicBands
