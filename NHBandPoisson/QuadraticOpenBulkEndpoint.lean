module

public import NHBandPoisson.QuadraticOpenBulkPrecision
public import NHBandPoisson.QuadraticOpenEndpointDrift

/-! Exact realization of the endpoint drift by the coupled open bulk Gaussian. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix InnerProductSpace ProbabilityTheory

namespace NHBandPoisson

def quadraticOpenBulkIncrementLaw (q W : ℝ) (n : ℕ) :
    Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
  multivariateGaussian 0 (W⁻¹ • (quadraticOpenBulkPrecision q n)⁻¹)

def quadraticOpenEndpointSum (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
  innerSL ℝ (WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ (1 : ℝ)))

theorem quadraticOpenEndpointSum_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    quadraticOpenEndpointSum n x = ∑ i, x i := by
  simp [quadraticOpenEndpointSum, innerSL_apply_apply, PiLp.inner_apply]

theorem quadraticOpenBulkPrecision_inv_mulVec_one {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    (quadraticOpenBulkPrecision q n)⁻¹ *ᵥ (fun _ ↦ 1) = fun _ ↦ (2 * (1 - q) / 3)⁻¹ := by
  let A := quadraticOpenBulkPrecision q n
  let a := 2 * (1 - q) / 3
  have ha : 0 < a := by unfold a; linarith only [hq']
  have he : A *ᵥ (fun _ ↦ a⁻¹) = fun _ ↦ 1 := by
    rw [quadraticOpenBulkPrecision_mulVec_const, mul_inv_cancel₀ ha.ne']
  change A⁻¹ *ᵥ (fun _ ↦ 1) = fun _ ↦ a⁻¹
  rw [← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_quadraticOpenBulkPrecision hq hq' n).isUnit),
    Matrix.one_mulVec]

theorem quadraticOpenBulkIncrementLaw_map_endpoint {q W : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hW : 0 < W) (n : ℕ) :
    (quadraticOpenBulkIncrementLaw q W n).map (quadraticOpenEndpointSum n) =
      gaussianReal 0 (quadraticOpenEndpointVariance q W (n + 2)) := by
  let K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := W⁻¹ • (quadraticOpenBulkPrecision q n)⁻¹
  let μ := quadraticOpenBulkIncrementLaw q W n
  let T := quadraticOpenEndpointSum n
  let v : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (fun _ ↦ 1)
  let : IsGaussian μ := by unfold μ quadraticOpenBulkIncrementLaw; infer_instance
  have hK : K.PosSemidef :=
    (posDef_quadraticOpenBulkPrecision hq hq' n).inv.posSemidef.smul (inv_nonneg.mpr hW.le)
  have hMean : (∫ x, T x ∂μ) = 0 := by
    rw [show (∫ x, T x ∂μ) = T (∫ x, x ∂μ) from T.integral_comp_comm IsGaussian.integrable_id]
    have hμ : (∫ x, x ∂μ) = 0 := by unfold μ quadraticOpenBulkIncrementLaw; exact integral_id_multivariateGaussian
    rw [hμ, map_zero]
  have hVar : variance (fun x ↦ T x) μ = 3 * ((n + 1 : ℕ) : ℝ) / (2 * W * (1 - q)) := by
    rw [← covariance_self T.continuous.measurable.aemeasurable]
    change cov[fun x ↦ ⟪v,x⟫_ℝ, fun x ↦ ⟪v,x⟫_ℝ; multivariateGaussian 0 K] = _
    rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hK]
    change (fun _ : Fin (n + 1) ↦ (1 : ℝ)) ⬝ᵥ (K *ᵥ (fun _ ↦ 1)) = _
    unfold K
    rw [Matrix.smul_mulVec, dotProduct_smul, quadraticOpenBulkPrecision_inv_mulVec_one hq hq' n]
    simp only [smul_eq_mul, dotProduct, one_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hW.ne', (sub_pos.mpr hq').ne']
  change μ.map T = _
  rw [IsGaussian.map_eq_gaussianReal T, hMean, hVar]
  congr 1

/-- Pushing forward a tilted law preserves its tilt when the tilting
observable factors through the same readout. -/
theorem map_tilted_comp_of_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {T : X → Y} (hT : Measurable T) {f : Y → ℝ} (hf : Measurable f) :
    (μ.tilted (f ∘ T)).map T = (μ.map T).tilted f := by
  have hG : Measurable (fun s ↦ Real.exp (f s)) := Real.measurable_exp.comp hf
  have hZ := integral_map hT.aemeasurable (μ := μ) hG.aestronglyMeasurable
  let g (s : Y) := ENNReal.ofReal (Real.exp (f s) / (∫ t, Real.exp (f t) ∂μ.map T))
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (hG.div_const _)
  unfold Measure.tilted
  change (μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (f (T x)) /
    (∫ y, Real.exp (f (T y)) ∂μ)))).map T = (μ.map T).withDensity g
  rw [← hZ]
  ext A hA
  rw [Measure.map_apply hT hA, withDensity_apply _ (hT hA), withDensity_apply _ hA,
    setLIntegral_map hA hg hT]

/-- The endpoint law obtained by tilting the actual coupled quadratic
bulk increments by their terminal deletion factor. -/
def quadraticOpenBulkTiltedIncrementLaw (q W : ℝ) (n : ℕ) :
    Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
  (quadraticOpenBulkIncrementLaw q W n).tilted (fun x ↦ quadraticOpenEndpointSum n x / 2)

theorem quadraticOpenBulkTiltedIncrementLaw_map_endpoint {q W : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hW : 0 < W) (n : ℕ) :
    (quadraticOpenBulkTiltedIncrementLaw q W n).map (quadraticOpenEndpointSum n) =
      quadraticOpenEndpointDriftLaw q W (n + 2) := by
  let T := quadraticOpenEndpointSum n
  let μ := quadraticOpenBulkIncrementLaw q W n
  let f (s : ℝ) := s / 2
  change (μ.tilted (f ∘ T)).map T = _
  rw [map_tilted_comp_of_measurable μ T.continuous.measurable (by unfold f; fun_prop),
    show μ.map T = _ from quadraticOpenBulkIncrementLaw_map_endpoint hq hq' hW n]
  rfl

theorem integral_exp_neg_quadraticOpenBulkTiltedIncrementLaw_three_quarters
    {q W : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hW : 0 < W) (n : ℕ) :
    (∫ x, Real.exp (-(3 / 4) * quadraticOpenEndpointSum n x) ∂quadraticOpenBulkTiltedIncrementLaw q W n) =
      Real.exp (-(9 / 64) * ((n + 1 : ℕ) : ℝ) / (W * (1 - q))) := by
  let T := quadraticOpenEndpointSum n
  let μ := quadraticOpenBulkTiltedIncrementLaw q W n
  let f (s : ℝ) := Real.exp (-(3 / 4) * s)
  have h := integral_map T.continuous.measurable.aemeasurable
    (show AEStronglyMeasurable f (μ.map T) by exact (by unfold f; fun_prop : Continuous f).measurable.aestronglyMeasurable)
  change ∫ x, f (T x) ∂μ = _
  rw [← h, show μ.map T = _ from quadraticOpenBulkTiltedIncrementLaw_map_endpoint hq hq' hW n]
  change (∫ s : ℝ, Real.exp (-(3 / 4) * s) ∂quadraticOpenEndpointDriftLaw q W (n + 2)) = _
  rw [integral_exp_neg_quadraticOpenEndpointDriftLaw_three_quarters hq' hW, show n + 2 - 1 = n + 1 by omega]

end NHBandPoisson
