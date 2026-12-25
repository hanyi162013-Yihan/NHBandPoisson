module

public import PeriodicBands.GaussianAffineFeatures

/-! # A Gaussian row contracts an actual coefficient tensor on its literal Hilbert norm scale -/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
namespace PeriodicBands
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
def gaussianSliceConstant (c : EuclideanSpace ℂ (Option ι × κ)) : EuclideanSpace ℂ κ :=
  WithLp.toLp 2 (fun h => c (none, h))
def gaussianSliceOperator (c : EuclideanSpace ℂ (Option ι × κ)) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℂ κ :=
  gaussianCoefficientOperator (fun i => WithLp.toLp 2 (fun h => c (some i, h)))
def gaussianSliceEvaluation (c : EuclideanSpace ℂ (Option ι × κ)) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℂ κ :=
  WithLp.toLp 2 (fun h => ∑ j, c (j, h) * gaussianAffineFeature j x)
theorem gaussian_slice_evaluation_affine (c : EuclideanSpace ℂ (Option ι × κ)) (x : EuclideanSpace ℝ ι) :
    gaussianSliceEvaluation c x = gaussianSliceConstant c + gaussianSliceOperator c x := by
  ext h
  simp only [gaussianSliceEvaluation, gaussianSliceConstant, gaussianSliceOperator,
    gaussian_coefficient_operator_apply, Fintype.sum_option, gaussianAffineFeature,
    mul_one, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, Complex.real_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact mul_comm _ _
theorem gaussian_slice_coefficient_scale (c : EuclideanSpace ℂ (Option ι × κ)) :
    gaussianAffineScale (gaussianSliceOperator c) (gaussianSliceConstant c) = ‖c‖ := by
  unfold gaussianAffineScale gaussianSliceOperator
  rw [gaussian_coefficient_operator_energy]
  have hEnergy : ‖gaussianSliceConstant c‖ ^ 2 +
      (∑ i : ι, ‖(WithLp.toLp 2 (fun h => c (some i, h)) : EuclideanSpace ℂ κ)‖ ^ 2) = ‖c‖ ^ 2 := by
    simp only [gaussianSliceConstant, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_option]
  rw [hEnergy, Real.sqrt_sq (norm_nonneg c)]
end PeriodicBands
