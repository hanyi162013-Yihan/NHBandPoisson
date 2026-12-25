module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Adding an independent scalar Gaussian along a fixed direction updates
a multivariate covariance by one outer product. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix InnerProductSpace NNReal

namespace NHBandPoisson

theorem multivariateGaussian_conv_gaussianRankOne {I : Type*} [Fintype I] [DecidableEq I]
    {S : Matrix I I ℝ} (hS : S.PosSemidef) (v : I → ℝ) (t : ℝ≥0) :
    multivariateGaussian (0 : EuclideanSpace ℝ I) S ∗
      (gaussianReal 0 t).map (fun z : ℝ ↦ z • WithLp.toLp 2 v) =
      multivariateGaussian 0 (S + (t : ℝ) • Matrix.vecMulVec v v) := by
  let u : EuclideanSpace ℝ I := WithLp.toLp 2 v
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ I) S
  let ν := (gaussianReal 0 t).map (fun z : ℝ ↦ z • u)
  have hν : AEMeasurable (fun z : ℝ ↦ z • u) (gaussianReal 0 t) :=
    (continuous_id.smul continuous_const).measurable.aemeasurable
  let : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hν).mpr inferInstance
  have hv : (Matrix.vecMulVec v v).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v
  have hT : (S + (t : ℝ) • Matrix.vecMulVec v v).PosSemidef := hS.add (hv.smul t.coe_nonneg)
  change μ ∗ ν = _
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_conv, charFun_multivariateGaussian hS, charFun_multivariateGaussian hT,
    charFun_map_eq_charFun_map_inner_one hν x]
  have hf : (fun z : ℝ ↦ ⟪z • u, x⟫_ℝ) = fun z ↦ (v ⬝ᵥ x.ofLp) * z := by
    funext z
    rw [real_inner_smul_left]
    simp [u, PiLp.inner_apply, dotProduct, mul_comm]
  rw [hf, charFun_map_mul, charFun_gaussianReal, ← Complex.exp_add]
  have he : x.ofLp ⬝ᵥ ((S + (t : ℝ) • Matrix.vecMulVec v v) *ᵥ x.ofLp) =
      x.ofLp ⬝ᵥ (S *ᵥ x.ofLp) + (t : ℝ) * (v ⬝ᵥ x.ofLp) ^ 2 := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_comm x.ofLp v]
    simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
    ring
  rw [he]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
    mul_one, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

end NHBandPoisson
