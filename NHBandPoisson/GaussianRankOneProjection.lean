module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! A unit Gaussian coordinate is independent of the remaining
orthogonal projection. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ProbabilityTheory

namespace NHBandPoisson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gaussianRankOneResidual (v : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ v).smulRight v

theorem gaussianRankOneResidual_apply (v x : E) :
    gaussianRankOneResidual v x = x - ⟪v, x⟫_ℝ • v := rfl

theorem gaussianRankOneResidual_add (v x : E) :
    gaussianRankOneResidual v x + ⟪v, x⟫_ℝ • v = x :=
  sub_add_cancel _ _

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem stdGaussian_map_unitInner (v : E) (hv : ‖v‖ = 1) :
    (stdGaussian E).map (innerSL ℝ v) = gaussianReal 0 1 := by
  rw [IsGaussian.map_eq_gaussianReal (innerSL ℝ v),
    integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, hv]
  norm_num

theorem indepFun_stdGaussian_rankOneResidual_unitInner (v : E) (hv : ‖v‖ = 1) :
    IndepFun (gaussianRankOneResidual v) (innerSL ℝ v) (stdGaussian E) := by
  let R := gaussianRankOneResidual v
  let L := innerSL ℝ v
  let μ := stdGaussian E
  have hG : HasGaussianLaw (fun x ↦ (R x, L x)) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun (R.prod L)
  refine hG.indepFun_of_covariance_inner fun u c ↦ ?_
  have h1 : (fun x ↦ ⟪u, R x⟫_ℝ) = fun x ↦ ⟪u - ⟪v, u⟫_ℝ • v, x⟫_ℝ := by
    ext x
    rw [show R x = x - ⟪v, x⟫_ℝ • v from gaussianRankOneResidual_apply v x]
    rw [inner_sub_right, real_inner_smul_right, inner_sub_left, real_inner_smul_left, real_inner_comm v u]
    ring
  have h2 : (fun x ↦ ⟪c, L x⟫_ℝ) = fun x ↦ ⟪c • v, x⟫_ℝ := by
    ext x
    rw [real_inner_smul_left]
    change inner ℝ c (L x) = c * L x
    simp [RCLike.inner_apply, mul_comm]
  rw [h1, h2, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covarianceBilin_stdGaussian, innerSL_apply_apply, real_inner_smul_right, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hv, real_inner_comm u v]
  ring

end NHBandPoisson
