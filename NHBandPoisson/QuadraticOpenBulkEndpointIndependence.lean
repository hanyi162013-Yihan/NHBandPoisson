module

public import NHBandPoisson.QuadraticOpenBulkCenteredPathLimit
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! The Gaussian endpoint is independent of the centered cumulative path. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix InnerProductSpace

namespace NHBandPoisson

theorem quadraticRingInterpolatedPath_const (n : ℕ) (c m : ℝ) :
    quadraticRingInterpolatedPath n c (WithLp.toLp 2 (fun _ : Fin n ↦ m)) = 0 := by
  ext t
  rw [quadraticRingInterpolatedPath_apply]
  change c * (∑ i, m * quadraticRingCenteredPrefixWeight n (t : ℝ) i) = 0
  simp only [← Finset.mul_sum, sum_quadraticRingCenteredPrefixWeight _ t.property, mul_zero]

theorem indepFun_quadraticOpenBulkCenteredPath_endpoint {q W : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hW : 0 < W) (n : ℕ) (c : ℝ) :
    IndepFun (quadraticRingInterpolatedPath (n + 1) c) (quadraticOpenEndpointSum n)
      (quadraticOpenBulkIncrementLaw q W n) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let A := quadraticOpenBulkPrecision q n
  let K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := W⁻¹ • A⁻¹
  let μ := quadraticOpenBulkIncrementLaw q W n
  let T := quadraticRingInterpolatedPath (n + 1) c
  let S := quadraticOpenEndpointSum n
  let u : E := WithLp.toLp 2 (fun _ ↦ 1)
  let : IsGaussian μ := by unfold μ quadraticOpenBulkIncrementLaw; infer_instance
  have hK : K.PosSemidef := (posDef_quadraticOpenBulkPrecision hq hq' n).inv.posSemidef.smul
    (inv_nonneg.mpr hW.le)
  have hG : HasGaussianLaw (fun x ↦ (T x, S x)) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun (T.prod S)
  apply hG.indepFun_of_covariance_strongDual
  intro L₁ L₂
  let v : E := (InnerProductSpace.toDual ℝ E).symm (L₁.comp T)
  have hT (x : E) : (L₁ ∘ T) x = ⟪v,x⟫_ℝ := by
    change (L₁.comp T) x = _
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := x) (y := L₁.comp T)).symm
  have hzero : (∑ i, v i) = 0 := by
    have h := hT u
    have hd : T u = 0 := quadraticRingInterpolatedPath_const (n + 1) c 1
    rw [Function.comp_apply, hd, map_zero, real_inner_comm] at h
    change 0 = quadraticOpenEndpointSum n v at h
    exact (quadraticOpenEndpointSum_apply n v).symm.trans h.symm
  have hS (x : E) : (L₂ ∘ S) x = L₂ 1 * ⟪u,x⟫_ℝ := by
    calc
      _ = L₂ (S x • (1 : ℝ)) := by simp
      _ = _ := by
        rw [map_smul, smul_eq_mul, mul_comm]
        rfl
  rw [funext hT, funext hS, covariance_const_mul_right, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id]
  have hCov := covarianceBilin_multivariateGaussian (μ := (0 : E)) hK
  change L₂ 1 * covarianceBilin (multivariateGaussian 0 K) v u = 0
  rw [hCov]
  change L₂ 1 * (v.ofLp ⬝ᵥ (K *ᵥ (fun _ ↦ 1))) = 0
  unfold K A
  rw [Matrix.smul_mulVec, dotProduct_smul, quadraticOpenBulkPrecision_inv_mulVec_one hq hq' n]
  simp only [dotProduct, ← Finset.sum_mul]
  change L₂ 1 * (W⁻¹ • ((∑ i, v i) * (2 * (1 - q) / 3)⁻¹)) = 0
  rw [hzero, zero_mul, smul_zero, mul_zero]

end NHBandPoisson
