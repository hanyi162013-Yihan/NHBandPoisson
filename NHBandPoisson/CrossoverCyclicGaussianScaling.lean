module

public import NHBandPoisson.CrossoverFreeGaussianRingEndpoint
public import NHBandPoisson.GaussianMatrixReadout

/-! The unrestricted cyclic Gaussian is homogeneous in the width. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory

namespace NHBandPoisson

theorem map_smul_quadraticRingReferenceGaussian {q δ W s : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hBulk : q ≤ 1 - δ) (hW : 0 < W) (hs : s ≠ 0) (L : ℕ) :
    (quadraticRingReferenceGaussian q (s ^ 2 * W) L).map
      (fun z : EuclideanSpace ℝ (Fin L) ↦ s • z) =
      quadraticRingReferenceGaussian q W L := by
  let S : Matrix (Fin L) (Fin L) ℝ := (s ^ 2 * W)⁻¹ • (flatScorePrecision q L)⁻¹
  let A : Matrix (Fin L) (Fin L) ℝ := s • 1
  have hδ' : δ ≤ 1 := by linarith
  have hS : S.PosSemidef :=
    (posDef_flatScorePrecision hq hδ hδ' hBulk _).inv.posSemidef.smul (by positivity)
  have hMap : (fun z : EuclideanSpace ℝ (Fin L) ↦ s • z) = gaussianMatrixReadout A := by
    funext z
    ext i
    rw [PiLp.smul_apply, gaussianMatrixReadout_eval]
    unfold A
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  change (multivariateGaussian 0 S).map (fun z : EuclideanSpace ℝ (Fin L) ↦ s • z) =
    multivariateGaussian 0 (W⁻¹ • (flatScorePrecision q L)⁻¹)
  rw [hMap, multivariateGaussian_map_gaussianMatrixReadout _ hS, map_zero]
  congr 1
  unfold A S
  rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, smul_smul, smul_smul]
  congr 1
  field_simp

end NHBandPoisson
