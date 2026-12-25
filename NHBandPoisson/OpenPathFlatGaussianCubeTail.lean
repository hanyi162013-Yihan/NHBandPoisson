module

public import NHBandPoisson.OpenPathCompensatedOuterIntegral
public import NHBandPoisson.QuadraticRingIncrementCubeTail

/-! Gaussian coordinate and cube tails for the exact open Hessian. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix InnerProductSpace NNReal

namespace NHBandPoisson

theorem hasSubgaussianMGF_openPathFlatCoordinate {q W : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (hW : 0 < W) {n : ℕ} (i : Fin (n + 1)) :
    HasSubgaussianMGF (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x i)
      (1 / (W * (2 * (1 - q) / 9)) : ℝ).toNNReal (openPathFlatQuadraticIncrementLaw q W n) := by
  let a := 2 * (1 - q) / 9
  let H := openPathFlatPrecision q n
  let K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := W⁻¹ • H⁻¹
  let μ := openPathFlatQuadraticIncrementLaw q W n
  let u := (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ)
  let v : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 u
  let D := innerSL ℝ v
  have hD (x : EuclideanSpace ℝ (Fin (n + 1))) : D x = x i := by
    change ⟪v, x⟫_ℝ = _
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply', RCLike.conj_to_real, v, u, Pi.single_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let _ : IsGaussian μ := by unfold μ openPathFlatQuadraticIncrementLaw; infer_instance
  have hLaw : HasGaussianLaw (fun x ↦ D x) μ := (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun D
  have hMean : (∫ x, D x ∂μ) = 0 := by
    rw [show (∫ x, D x ∂μ) = D (∫ x, x ∂μ) from D.integral_comp_comm IsGaussian.integrable_id]
    rw [show (∫ x, x ∂μ) = 0 from integral_id_multivariateGaussian, map_zero]
  have ha : 0 < a := by unfold a; positivity [sub_pos.mpr hq']
  have hH : H.PosDef := posDef_openPathFlatPrecision hq hq' n
  have hK : K.PosSemidef := hH.inv.posSemidef.smul (inv_nonneg.mpr hW.le)
  have hVar : variance (fun x ↦ D x) μ ≤ ((1 / (W * a) : ℝ).toNNReal : ℝ) := by
    rw [← covariance_self D.continuous.measurable.aemeasurable]
    change cov[fun x ↦ ⟪v,x⟫_ℝ, fun x ↦ ⟪v,x⟫_ℝ; multivariateGaussian 0 K] ≤ _
    rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hK]
    change u ⬝ᵥ ((W⁻¹ • H⁻¹) *ᵥ u) ≤ _
    rw [Matrix.smul_mulVec, dotProduct_smul, Real.coe_toNNReal _ (by positivity)]
    have hInv := inverse_quadratic_le_of_coercive hH ha (openPathFlatPrecision_quadratic_ge hq hq'.le n) u
    have hu : (∑ j, u j ^ 2) = 1 := by
      simp only [u, Pi.single_apply, apply_ite (fun r : ℝ ↦ r ^ 2), one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0),
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hu] at hInv
    exact (mul_le_mul_of_nonneg_left hInv (inv_nonneg.mpr hW.le)).trans_eq (by field_simp [hW.ne', ha.ne'])
  simpa only [hD] using hasSubgaussianMGF_of_centered_hasGaussianLaw_le hLaw hMean hVar

theorem measureReal_openPathFlatQuadraticIncrementLaw_map_ofLp_cube_compl_le {q W R : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (hW : 0 < W) (hR : 0 ≤ R) (n : ℕ) :
    ((openPathFlatQuadraticIncrementLaw q W n).map (fun x ↦ x.ofLp)).real (openPathIncrementCube n R)ᶜ ≤
      2 * ((n + 1 : ℕ) : ℝ) * Real.exp (-(W * (2 * (1 - q) / 9) * R ^ 2 / 2)) := by
  let μ := openPathFlatQuadraticIncrementLaw q W n
  let a := 2 * (1 - q) / 9
  let E (i : Fin (n + 1)) : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | R < |x i|}
  let f (x : EuclideanSpace ℝ (Fin (n + 1))) := x.ofLp
  have hf : Measurable f := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.measurable
  have ha : 0 < a := by unfold a; positivity [sub_pos.mpr hq']
  let _ : IsProbabilityMeasure μ := by unfold μ openPathFlatQuadraticIncrementLaw; infer_instance
  have hOne (i : Fin (n + 1)) : μ.real (E i) ≤ 2 * Real.exp (-(W * a * R ^ 2 / 2)) := by
    have h := measureReal_abs_gt_le_of_subgaussian
      (hasSubgaussianMGF_openPathFlatCoordinate hq hq' hW i) hR
    have he : -R ^ 2 / (2 * (((1 / (W * a) : ℝ).toNNReal : ℝ))) = -(W * a * R ^ 2 / 2) := by
      rw [Real.coe_toNNReal _ (by positivity)]
      field_simp [hW.ne', ha.ne']
    change μ.real (E i) ≤ 2 * Real.exp (-R ^ 2 / (2 * (((1 / (W * a) : ℝ).toNNReal : ℝ)))) at h
    rwa [he] at h
  have hE : f ⁻¹' (openPathIncrementCube n R)ᶜ = ⋃ i, E i := by
    ext x
    rw [mem_preimage, mem_compl_iff, mem_openPathIncrementCube, mem_iUnion]
    change (¬∀ i, |x i| ≤ R) ↔ ∃ i, R < |x i|
    simp only [not_forall, not_le]
  change (μ.map f).real (openPathIncrementCube n R)ᶜ ≤ _
  rw [map_measureReal_apply hf (measurableSet_openPathIncrementCube _ _).compl, hE]
  calc
    _ ≤ ∑ i, μ.real (E i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin (n + 1), 2 * Real.exp (-(W * a * R ^ 2 / 2)) :=
      Finset.sum_le_sum fun i _ ↦ hOne i
    _ = _ := by simp [nsmul_eq_mul, a]; ring

end NHBandPoisson
