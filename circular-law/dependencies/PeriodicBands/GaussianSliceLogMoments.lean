module

public import PeriodicBands.GaussianCoefficientSlice
public import PeriodicBands.GaussianAffineLogIncrement

/-! # Evaluating one actual Gaussian group preserves coefficient energy and has universal log-increment moments -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

def gaussianSliceLogIncrement (c : EuclideanSpace ℂ (Option ι × κ)) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.log ‖gaussianSliceEvaluation c x‖ - Real.log ‖c‖

theorem gaussian_slice_evaluation_continuous :
    Continuous (fun p : EuclideanSpace ℂ (Option ι × κ) × EuclideanSpace ℝ ι =>
      gaussianSliceEvaluation p.1 p.2) := by
  unfold gaussianSliceEvaluation
  apply (PiLp.continuous_toLp 2 (fun _ : κ => ℂ)).comp
  apply continuous_pi
  intro h
  simp only [Fintype.sum_option, gaussianAffineFeature, mul_one]
  fun_prop

theorem gaussian_slice_log_increment_measurable :
    Measurable (fun p : EuclideanSpace ℂ (Option ι × κ) × EuclideanSpace ℝ ι =>
      gaussianSliceLogIncrement p.1 p.2) := by
  exact gaussian_slice_evaluation_continuous.norm.measurable.log.sub continuous_fst.norm.measurable.log

theorem gaussian_slice_second_moment (c : EuclideanSpace ℂ (Option ι × κ)) :
    Integrable (fun x => ‖gaussianSliceEvaluation c x‖ ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      (∫ x, ‖gaussianSliceEvaluation c x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)) = ‖c‖ ^ 2 := by
  have h := gaussian_affine_operator_energy_moment (gaussianSliceOperator c) (gaussianSliceConstant c)
  refine ⟨by simpa only [gaussian_slice_evaluation_affine] using h.1, ?_⟩
  simp_rw [gaussian_slice_evaluation_affine]
  rw [gaussian_affine_scale_actual_second_moment, gaussian_slice_coefficient_scale]

theorem gaussian_slice_log_increment_moments (c : EuclideanSpace ℂ (Option ι × κ)) :
    let μ := stdGaussian (EuclideanSpace ℝ ι)
    Integrable (gaussianSliceLogIncrement c) μ ∧
      Integrable (fun x => gaussianSliceLogIncrement c x ^ 2) μ ∧
      -(4 * (18 + Real.exp 1)) ≤ (∫ x, gaussianSliceLogIncrement c x ∂μ) ∧
      (∫ x, gaussianSliceLogIncrement c x ∂μ) ≤ 0 ∧
      (∫ x, gaussianSliceLogIncrement c x ^ 2 ∂μ) ≤ 32 * (18 + Real.exp 1) := by
  have hFun : gaussianSliceLogIncrement c =
      gaussianAffineLogIncrement (gaussianSliceOperator c) (gaussianSliceConstant c) := by
    funext x
    rw [gaussianSliceLogIncrement, gaussianAffineLogIncrement,
      gaussian_slice_evaluation_affine, gaussian_slice_coefficient_scale]
  rw [hFun]
  exact gaussian_affine_log_increment_total _ _

end PeriodicBands
