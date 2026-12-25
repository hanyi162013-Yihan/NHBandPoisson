module

public import NHBandPoisson.GinibreFrameTangentNormalization

/-! The two pinned scalar Gaussian normalizers cancel the
tangent Fourier determinant in the rank-one density. -/

@[expose] public noncomputable section

open scoped ENNReal

namespace NHBandPoisson

theorem ginibreScalarTangentPartition_sq_mul_fourierDeterminant (l : ℕ)
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) :
    (ginibreScalarTangentPartition l q W).toReal^2*ginibreTangentFourierDeterminant l q =
      (l+1:ℝ)*(2*Real.pi/W)^l := by
  have hD := ginibreTangentFourierDeterminant_pos hq hδ hδ₁ hBulk l
  have hL : 0<(l+1:ℝ) := by positivity
  have hπ : 0<2*Real.pi/W := div_pos (by positivity) hW
  rw [ginibreScalarTangentPartition_eq_pinnedDet hq hδ hδ₁ hBulk hW,
    det_ginibrePinnedTangentHessian, ENNReal.toReal_ofReal (by positivity),
    mul_pow, inv_pow, Real.sq_sqrt (div_nonneg hD.le hL.le),
    ← pow_mul, Nat.mul_comm l 2, pow_mul, Real.sq_sqrt hπ.le]
  field_simp

end NHBandPoisson
