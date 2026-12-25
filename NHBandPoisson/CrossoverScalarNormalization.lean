module

public import NHBandPoisson.GinibreFrameTangentFourierDeterminant

/-! The two scalar Gaussian reference partitions cancel the
nonconstant flat determinant, uniformly in the bulk parameter. -/

@[expose] public noncomputable section

open Matrix
open scoped ENNReal

namespace NHBandPoisson

theorem crossoverScalar_tangentPartition_sq_mul_fourierDet {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) (n : ℕ) :
    (ginibreScalarTangentPartition n q W).toReal^2*ginibreTangentFourierDeterminant n q=
      (n+1:ℝ)*(2*Real.pi/W)^n := by
  have hL : 0<(n+1:ℝ) := by positivity
  have hPos := (posDef_ginibrePinnedTangentHessian hq hδ hδ' hBulk n).det_pos
  rw [det_ginibrePinnedTangentHessian] at hPos
  have hD : 0<ginibreTangentFourierDeterminant n q := (lt_div_iff₀ hL).mp hPos |>.trans_le' (by simp)
  have hZ := ginibreScalarTangentPartition_eq_pinnedDet (n:=n) hq hδ hδ' hBulk hW
  rw [det_ginibrePinnedTangentHessian] at hZ
  rw [hZ,ENNReal.toReal_ofReal (by positivity),mul_pow,inv_pow,Real.sq_sqrt (by positivity),
    ← pow_mul,Nat.mul_comm n 2,pow_mul,Real.sq_sqrt (by positivity),inv_div]
  field_simp

theorem crossoverScalar_tangentPartition_compensated_eq_center {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) (n : ℕ) :
    (ginibreScalarTangentPartition n q W).toReal^2*ginibreTangentFourierDeterminant n q=
      (ginibreScalarTangentPartition n 0 W).toReal^2*ginibreTangentFourierDeterminant n 0 := by
  rw [crossoverScalar_tangentPartition_sq_mul_fourierDet hq hδ hδ' hBulk hW,
    crossoverScalar_tangentPartition_sq_mul_fourierDet le_rfl hδ hδ' (sub_nonneg.mpr hδ') hW]

end NHBandPoisson
