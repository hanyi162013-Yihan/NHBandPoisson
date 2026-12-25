module

public import PeriodicBands.GaussianAffineScale

/-! # The actual real Gaussian linear operator associated with a finite family of Hilbert-valued coefficients -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gaussianCoefficientOperator (v : ι → E) : EuclideanSpace ℝ ι →L[ℝ] E :=
  ((EuclideanSpace.basisFun ι ℝ).toBasis.constr ℝ v).toContinuousLinearMap

theorem gaussian_coefficient_operator_basis (v : ι → E) (i : ι) :
    gaussianCoefficientOperator v (EuclideanSpace.basisFun ι ℝ i) = v i := by
  simp [gaussianCoefficientOperator]

theorem gaussian_coefficient_operator_apply (v : ι → E) (x : EuclideanSpace ℝ ι) :
    gaussianCoefficientOperator v x = ∑ i, x i • v i := by
  rw [real_operator_coordinate_expansion (gaussianCoefficientOperator v) x]
  simp only [gaussian_coefficient_operator_basis]

theorem gaussian_coefficient_operator_energy (v : ι → E) :
    gaussianOperatorEnergy (gaussianCoefficientOperator v) = ∑ i, ‖v i‖ ^ 2 := by
  simp only [gaussianOperatorEnergy, gaussian_coefficient_operator_basis]

end PeriodicBands
