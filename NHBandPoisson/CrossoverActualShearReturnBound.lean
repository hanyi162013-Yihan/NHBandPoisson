module

public import NHBandPoisson.CrossoverActualShearReturnRatio
public import NHBandPoisson.GinibreFrameCyclicRowBounds
public import NHBandPoisson.GinibreFrameDiagonalJacobian
public import NHBandPoisson.GinibreFrameJacobianPointwiseMoments

/-! The finite return-density factor is controlled by the supremum of
the logarithmic diagonal path of the frozen weights. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

set_option maxHeartbeats 3800000 in
theorem ginibreActualFrozenShear_returnRatio_le_logPath
    {k l : ℕ} (f : GinibreTangentFrozenComponent k→RingIncrements (l+1))
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hBulk : q≤1-δ) (hW : 0<W) :
    let P := (crossoverPositiveShearFrozenPaths k l f).1
    ginibreRowConstraintDensityRatio (ginibreCyclicComplexRowCovariance l q W)
      (ginibreTangentFrozenClosingWeight f)≤
      (2/min (2/3:ℝ) (2*δ))^k*Real.exp (2*(k:ℝ)*‖P‖) := by
  intro P
  let a (i : Fin l) := ginibreTangentFrozenDiagonal f i.castSucc
  let x := (ginibreFrameSuccessiveClosure l k
    (ginibreFrameTangentFreeCoordinates (ginibreTangentFrozenLeadingComponents f))).1
  let E := ginibreFrameClosingRowWeight a x
  let u := ginibreFrameClosingRowWeightExponent a x
  have hE : ginibreTangentFrozenClosingWeight f=E := rfl
  have hP (i : Fin (l+1)) (j : Fin k) : P (crossoverGridEndpoint l i.castSucc) j=u i j := by
    unfold P crossoverPositiveShearFrozenPaths
    dsimp only
    rw [crossoverLatticeInterpolatedPath_at_grid (E:=Fin k→ℝ),
      Fin.snoc_castSucc (α:=fun _ ↦ Fin k→ℝ)]
    change Real.log ((ginibreFrameClosingRowWeight a x i j j).re)=_
    rw [(ginibreFrameClosingRowWeight_lower_and_diag a x i).2 j,Complex.ofReal_re,Real.log_exp]
  have hU (i : Fin (l+1)) (j : Fin k) : |u i j|≤‖P‖ := by
    rw [← hP i j,← Real.norm_eq_abs]
    exact (norm_le_pi_norm (P (crossoverGridEndpoint l i.castSucc)) j).trans
      (ContinuousMap.norm_coe_le_norm P _)
  have hRow := ginibreFrameFrozenRow_cyclic_densityRatio_le hq hδ hBulk hW a x
  dsimp only at hRow
  change ginibreRowConstraintDensityRatio _ E≤_ at hRow
  have hJ : (Complex.normSq (ginibreFrameMeanWeight E).det)⁻¹=ginibreFrameRowJacobian u := by
    have h := congrArg ENNReal.toReal (ginibreFrameClosingRowJacobian_eq_realRowJacobian a x)
    unfold ginibreFrameClosingRowJacobian at h
    change (ENNReal.ofReal ((Complex.normSq (ginibreFrameMeanWeight E).det)⁻¹)).toReal=
      (ENNReal.ofReal (ginibreFrameRowJacobian u)).toReal at h
    rwa [ENNReal.toReal_ofReal (inv_nonneg.mpr (Complex.normSq_nonneg _)),
      ENNReal.toReal_ofReal (ginibreFrameRowJacobian_pos u).le] at h
  rw [hE]
  apply hRow.trans
  rw [hJ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.exp_log (ginibreFrameRowJacobian_pos u)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_log_ginibreFrameRowJacobian_le u hU))

end NHBandPoisson
