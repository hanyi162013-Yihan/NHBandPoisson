module

public import NHBandPoisson.OpenPathFlatEndpointInverse
public import NHBandPoisson.QuadraticOpenBulkEndpoint

/-! The Gaussian endpoint for the exact flat Hessian after removing its
linear boundary term, with a finite correction to the bulk prediction. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Matrix InnerProductSpace

namespace NHBandPoisson

private theorem multivariateGaussian_map_inner_zero {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hK : K.PosSemidef) (v : EuclideanSpace ℝ I) :
    (multivariateGaussian (0 : EuclideanSpace ℝ I) K).map (innerSL ℝ v) =
      gaussianReal 0 (v.ofLp ⬝ᵥ (K *ᵥ v.ofLp)).toNNReal := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ I) K
  let T := innerSL ℝ v
  have hMean : (∫ x, T x ∂μ) = 0 := by
    rw [show (∫ x, T x ∂μ) = T (∫ x, x ∂μ) from T.integral_comp_comm IsGaussian.integrable_id]
    rw [show (∫ x, x ∂μ) = 0 from integral_id_multivariateGaussian, map_zero]
  have hVar : variance (fun x ↦ T x) μ = v.ofLp ⬝ᵥ (K *ᵥ v.ofLp) := by
    rw [← covariance_self T.continuous.measurable.aemeasurable]
    change cov[fun x ↦ ⟪v,x⟫_ℝ, fun x ↦ ⟪v,x⟫_ℝ; μ] = _
    rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hK]
  change μ.map T = _
  rw [IsGaussian.map_eq_gaussianReal T, hMean, hVar]

def openPathFlatQuadraticIncrementLaw (q W : ℝ) (n : ℕ) :
    Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
  multivariateGaussian 0 (W⁻¹ • (openPathFlatPrecision q n)⁻¹)

def openPathFlatEndpointVariance (q W : ℝ) (n : ℕ) : ℝ≥0 :=
  (W⁻¹ * (∑ i, ((openPathFlatPrecision q n)⁻¹ *ᵥ (fun _ ↦ 1)) i)).toNNReal

theorem coe_openPathFlatEndpointVariance {q W : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hW : 0 ≤ W) (n : ℕ) :
    (openPathFlatEndpointVariance q W n : ℝ) =
      W⁻¹ * (∑ i, ((openPathFlatPrecision q n)⁻¹ *ᵥ (fun _ ↦ 1)) i) := by
  apply Real.coe_toNNReal
  apply mul_nonneg (inv_nonneg.mpr hW)
  have h := (posDef_openPathFlatPrecision hq hq' n).inv.posSemidef.dotProduct_mulVec_nonneg (fun _ ↦ 1)
  simpa only [star_trivial, dotProduct, one_mul] using h

theorem openPathFlatQuadraticIncrementLaw_map_endpoint {q W : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (hW : 0 ≤ W) (n : ℕ) :
    (openPathFlatQuadraticIncrementLaw q W n).map (quadraticOpenEndpointSum n) =
      gaussianReal 0 (openPathFlatEndpointVariance q W n) := by
  let K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := W⁻¹ • (openPathFlatPrecision q n)⁻¹
  have hK : K.PosSemidef := (posDef_openPathFlatPrecision hq hq' n).inv.posSemidef.smul
    (inv_nonneg.mpr hW)
  unfold openPathFlatQuadraticIncrementLaw quadraticOpenEndpointSum
  rw [multivariateGaussian_map_inner_zero hK]
  congr 1
  change ((fun _ : Fin (n + 1) ↦ (1 : ℝ)) ⬝ᵥ
    ((W⁻¹ • (openPathFlatPrecision q n)⁻¹) *ᵥ (fun _ ↦ 1))).toNNReal = _
  rw [Matrix.smul_mulVec, dotProduct_smul]
  simp only [smul_eq_mul, dotProduct, one_mul, openPathFlatEndpointVariance]

theorem abs_openPathFlatEndpointVariance_sub_bulk_le {q W : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (hW : 0 < W) (n : ℕ) :
    let a := 2 * (1 - q) / 3
    let c := 2 * (1 - q) / 9
    let b := (4 * q - 1) / 12
    |(openPathFlatEndpointVariance q W n : ℝ) - (quadraticOpenEndpointVariance q W (n + 2) : ℝ)| ≤
      W⁻¹ * ((|b| / a) * (2 / a + (|b| / a) * (4 / c))) := by
  intro a c b
  have ha : 0 < a := by dsimp [a]; linarith only [hq']
  rw [coe_openPathFlatEndpointVariance hq hq' hW.le, coe_quadraticOpenEndpointVariance hq' hW,
    show n + 2 - 1 = n + 1 by omega]
  have he : 3 * ((n + 1 : ℕ) : ℝ) / (2 * W * (1 - q)) =
      W⁻¹ * (((n + 1 : ℕ) : ℝ) / a) := by
    dsimp [a]
    field_simp [hW.ne', (sub_pos.mpr hq').ne']
  rw [he, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hW)]
  exact mul_le_mul_of_nonneg_left (abs_sum_openPathFlatPrecision_inv_mulVec_one_sub_le hq hq' n)
    (inv_nonneg.mpr hW.le)

def openPathFlatQuadraticTiltedLaw (q W : ℝ) (n : ℕ) :
    Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
  (openPathFlatQuadraticIncrementLaw q W n).tilted (fun x ↦ quadraticOpenEndpointSum n x / 2)

theorem openPathFlatQuadraticTiltedLaw_map_endpoint {q W : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (hW : 0 ≤ W) (n : ℕ) :
    let d := openPathFlatEndpointVariance q W n
    (openPathFlatQuadraticTiltedLaw q W n).map (quadraticOpenEndpointSum n) =
      gaussianReal ((d : ℝ) / 2) d := by
  intro d
  let T := quadraticOpenEndpointSum n
  let f (s : ℝ) := s / 2
  change ((openPathFlatQuadraticIncrementLaw q W n).tilted (f ∘ T)).map T = _
  rw [map_tilted_comp_of_measurable _ T.continuous.measurable (by unfold f; fun_prop),
    openPathFlatQuadraticIncrementLaw_map_endpoint hq hq' hW]
  simpa only [d, f, zero_add, div_eq_mul_inv, one_mul, mul_comm] using
    gaussianReal_tilted_linear 0 (1 / 2) d

/-- The terminal exponential moment using the exact flat Hessian. -/
theorem integral_exp_neg_openPathFlatQuadraticTiltedLaw_three_quarters
    {q W : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hW : 0 ≤ W) (n : ℕ) :
    (∫ x, Real.exp (-(3 / 4) * quadraticOpenEndpointSum n x) ∂openPathFlatQuadraticTiltedLaw q W n) =
      Real.exp (-(3 / 32) * (openPathFlatEndpointVariance q W n : ℝ)) := by
  let T := quadraticOpenEndpointSum n
  let μ := openPathFlatQuadraticTiltedLaw q W n
  let d := openPathFlatEndpointVariance q W n
  let f (s : ℝ) := Real.exp (-(3 / 4) * s)
  have hf : Continuous f := by unfold f; fun_prop
  have h := integral_map T.continuous.measurable.aemeasurable
    (show AEStronglyMeasurable f (μ.map T) from hf.measurable.aestronglyMeasurable)
  change (∫ x, f (T x) ∂μ) = _
  rw [← h, show μ.map T = gaussianReal ((d : ℝ) / 2) d from
    openPathFlatQuadraticTiltedLaw_map_endpoint hq hq' hW n]
  change mgf id (gaussianReal ((d : ℝ) / 2) d) (-(3 / 4)) = _
  rw [mgf_id_gaussianReal]
  change _ = Real.exp (-(3 / 32) * (d : ℝ))
  apply congrArg Real.exp
  ring

end NHBandPoisson
