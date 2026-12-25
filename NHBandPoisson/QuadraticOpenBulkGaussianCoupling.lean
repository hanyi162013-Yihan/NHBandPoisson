module

public import NHBandPoisson.QuadraticOpenBulkEndpoint
public import NHBandPoisson.QuadraticOpenBulkInverseBoundary
public import NHBandPoisson.MultivariateGaussianRankOneConv

/-! Couple the coupled open and periodic Gaussian increments by adding one
scalar Gaussian in a zero-sum direction. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators NNReal

namespace NHBandPoisson

theorem exists_open_bulk_gaussian_conv {q W : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hW : 0 < W) (n : ℕ) :
    ∃ (u : Fin (n + 1) → ℝ) (t : ℝ),
      (∑ i, u i) = 0 ∧ (∑ i, |u i|) ≤ 9 / (1 - q) ∧ |t| ≤ 1 / (1 - q) ∧
      let G := (gaussianReal 0 (|t| / W).toNNReal).map (fun s : ℝ ↦ s • WithLp.toLp 2 u)
      (0 ≤ t → quadraticOpenBulkIncrementLaw q W n = quadraticRingReferenceGaussian q W (n + 1) ∗ G) ∧
      (t ≤ 0 → quadraticRingReferenceGaussian q W (n + 1) = quadraticOpenBulkIncrementLaw q W n ∗ G) := by
  obtain ⟨u, t, he, hsum, hu, ht⟩ := exists_open_bulk_inverse_boundary_update hq hq' n
  let R := W⁻¹ • (flatScorePrecision q (n + 1))⁻¹
  let O := W⁻¹ • (quadraticOpenBulkPrecision q n)⁻¹
  let G := (gaussianReal 0 (|t| / W).toNNReal).map (fun s : ℝ ↦ s • WithLp.toLp 2 u)
  let δ := 1 - q
  have hδ : 0 < δ := sub_pos.mpr hq'
  have hδ₁ : δ ≤ 1 := sub_le_self _ hq
  have hqδ : q ≤ 1 - δ := by unfold δ; linarith
  have hR : R.PosSemidef := (posDef_flatScorePrecision hq hδ hδ₁ hqδ (n + 1)).inv.posSemidef.smul
    (inv_nonneg.mpr hW.le)
  have hO : O.PosSemidef := (posDef_quadraticOpenBulkPrecision hq hq' n).inv.posSemidef.smul
    (inv_nonneg.mpr hW.le)
  have hDelta : O - R = (t / W) • Matrix.vecMulVec u u := by
    unfold R O
    rw [← smul_sub, he, smul_smul, div_eq_mul_inv, mul_comm]
  have hσ : ((|t| / W).toNNReal : ℝ) = |t| / W :=
    Real.coe_toNNReal _ (div_nonneg (abs_nonneg _) hW.le)
  refine ⟨u, t, hsum, hu, ht, ?_, ?_⟩
  · intro ht₀
    change multivariateGaussian 0 O = multivariateGaussian 0 R ∗ G
    have h := multivariateGaussian_conv_gaussianRankOne hR u (|t| / W).toNNReal
    change multivariateGaussian 0 R ∗ G =
      multivariateGaussian 0 (R + ((|t| / W).toNNReal : ℝ) • Matrix.vecMulVec u u) at h
    rw [h, hσ, abs_of_nonneg ht₀, ← hDelta, add_sub_cancel]
  · intro ht₀
    change multivariateGaussian 0 R = multivariateGaussian 0 O ∗ G
    have h := multivariateGaussian_conv_gaussianRankOne hO u (|t| / W).toNNReal
    change multivariateGaussian 0 O ∗ G =
      multivariateGaussian 0 (O + ((|t| / W).toNNReal : ℝ) • Matrix.vecMulVec u u) at h
    rw [h, hσ, abs_of_nonpos ht₀, neg_div, neg_smul, ← hDelta]
    congr 1
    abel

end NHBandPoisson
