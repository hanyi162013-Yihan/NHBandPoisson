module

public import NHBandPoisson.GinibreFrameHierarchicalLaw
public import NHBandPoisson.GinibreFrameDiagonalJacobian

/-! The product of closing ratios is bounded by the same diagonal
Jacobian that appears in the rowwise change of coordinates. -/

@[expose] public noncomputable section

open scoped ENNReal

namespace NHBandPoisson

theorem ginibreFrameHierarchicalDensity_le_diagonalJacobian
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hBulk : q≤1-δ) (hW : 0<W)
    (k n : ℕ) (y : Fin n → HermitianMatrixCoordinates k) :
    ginibreFrameHierarchicalDensity n q W k y≤
      ENNReal.ofReal ((2/min (2/3:ℝ) (2*δ))^(ginibreTriangularDimension k) *
        ginibreFrameDiagonalJacobian y) := by
  let C := 2/min (2/3:ℝ) (2*δ)
  have hC : 0≤C := by unfold C; positivity
  induction k with
  | zero =>
    have : IsEmpty (FlagLowerEntry 0) := ⟨fun p ↦ Fin.elim0 p.1⟩
    simp [ginibreFrameHierarchicalDensity,ginibreTriangularDimension,ginibreFrameDiagonalJacobian]
  | succ k ih =>
    let t := ginibreFrameRankReadout y
    let x := t.1
    let a := t.2.1
    let w := t.2.2
    have hy : ginibreFrameRankAssemble x a w=y := ginibreFrameRankAssemble_readout y
    have hR := ginibreFrameFrozenRow_cyclic_densityRatio_le hq hδ hBulk hW a x
    let E := ginibreFrameClosingRowWeight a x
    change ginibreRowConstraintDensityRatio (ginibreCyclicComplexRowCovariance n q W) E≤
      C^k*(Complex.normSq (ginibreFrameMeanWeight E).det)⁻¹ at hR
    have hJ := ginibreFrameClosingRowJacobian_eq_realRowJacobian a x
    change ENNReal.ofReal (Complex.normSq (ginibreFrameMeanWeight E).det)⁻¹ =
      ENNReal.ofReal (ginibreFrameRowJacobian (ginibreFrameClosingRowWeightExponent a x)) at hJ
    have hPrev := ih x
    change _ ≤ ENNReal.ofReal (C^(ginibreTriangularDimension k)*ginibreFrameDiagonalJacobian x) at hPrev
    rw [ENNReal.ofReal_mul (pow_nonneg hC _)] at hPrev
    have hRow := ENNReal.ofReal_le_ofReal hR
    rw [ENNReal.ofReal_mul (pow_nonneg hC k),hJ] at hRow
    have h := mul_le_mul' hPrev hRow
    rw [← hy,ginibreFrameHierarchicalDensity_assemble,ginibreFrameDiagonalJacobian_assemble]
    change _ ≤ ENNReal.ofReal (C^(ginibreTriangularDimension (k+1)) *
      (ginibreFrameDiagonalJacobian x*ginibreFrameRowJacobian (ginibreFrameClosingRowWeightExponent a x)))
    refine h.trans_eq ?_
    have hd : ginibreTriangularDimension (k+1)=ginibreTriangularDimension k+k := by
      unfold ginibreTriangularDimension
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hd,pow_add,ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hC _) (pow_nonneg hC _)),
      ENNReal.ofReal_mul (pow_nonneg hC (ginibreTriangularDimension k)),
      ENNReal.ofReal_mul (ginibreFrameDiagonalJacobian_pos x).le]
    ac_rfl

end NHBandPoisson
