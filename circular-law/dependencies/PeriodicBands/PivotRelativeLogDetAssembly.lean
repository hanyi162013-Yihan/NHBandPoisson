module

public import PeriodicBands.PivotExposureSchurIdentity
public import PeriodicBands.SmallOperatorPerturbation
public import PeriodicBands.FreshPolarShiftBudget

/-! # Deterministic assembly of a pivot estimate and a fresh inverse-volume estimate -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def pivotExposedCorrection {r s : ℕ} (K : Matrix (Fin r) (Fin r) ℂ)
    (X : Matrix (Fin r) (Fin s) ℂ) (Y : Matrix (Fin s) (Fin r) ℂ)
    (H : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  (pivotShearedExposure X Y H).submatrix Sum.inr Sum.inr -
    (pivotShearedExposure X Y H).submatrix Sum.inr Sum.inl *
      (K + H.submatrix Sum.inl Sum.inl)⁻¹ * (pivotShearedExposure X Y H).submatrix Sum.inl Sum.inr

theorem pivot_relative_log_det_assembly {r s : ℕ} (K : Matrix (Fin r) (Fin r) ℂ)
    (E Z : Matrix (Fin s) (Fin s) ℂ) (X : Matrix (Fin r) (Fin s) ℂ)
    (Y : Matrix (Fin s) (Fin r) ℂ)
    (H : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ)
    (hK : IsUnit K) (hSmall : ‖K⁻¹ * H.submatrix Sum.inl Sum.inl‖ ≤ 1 / 2)
    {balance inverse noise correction ε : ℝ}
    (hBalance : graphLogVolume (lowerBlockShear Y * Matrix.fromBlocks K 0 0 E * upperBlockShear X) ≤
      Real.log ‖K.det‖ + graphLogVolume E + balance)
    (hNoise : graphLogVolume Z ≤ noise)
    (hCorrection : graphLogVolume (pivotExposedCorrection K X Y H) ≤ correction)
    (hSquare : IsUnit (Z + (E + pivotExposedCorrection K X Y H)))
    (hInverse : graphLogVolume (Z + (E + pivotExposedCorrection K X Y H))⁻¹ ≤
      inverse + ε * graphLogVolume (lowerBlockShear Y * Matrix.fromBlocks K 0 0 E * upperBlockShear X)) :
    IsUnit (lowerBlockShear Y * Matrix.fromBlocks K 0 0 E * upperBlockShear X + H + Matrix.fromBlocks 0 0 0 Z) ∧
    (1 - ε) * graphLogVolume (lowerBlockShear Y * Matrix.fromBlocks K 0 0 E * upperBlockShear X) -
      (balance + (r : ℝ) / 2 * Real.log 5 + noise + correction +
        2 * (s : ℝ) * Real.log 2 + inverse) ≤
      Real.log ‖(lowerBlockShear Y * Matrix.fromBlocks K 0 0 E * upperBlockShear X + H +
        Matrix.fromBlocks 0 0 0 Z).det‖ := by
  obtain ⟨hPivot, _, hPivotLog⟩ := small_relative_pivot_perturbation K (H.submatrix Sum.inl Sum.inl) hK hSmall
  have hDet := pivot_exposure_determinant_identity K E Z X Y H hPivot
  change (lowerBlockShear Y * Matrix.fromBlocks K 0 0 E * upperBlockShear X + H +
      Matrix.fromBlocks 0 0 0 Z).det =
    (K + H.submatrix Sum.inl Sum.inl).det * (Z + (E + pivotExposedCorrection K X Y H)).det at hDet
  have hPivotDet := (Matrix.isUnit_iff_isUnit_det _).mp hPivot
  have hSquareDet := (Matrix.isUnit_iff_isUnit_det _).mp hSquare
  have hFull : IsUnit (lowerBlockShear Y * Matrix.fromBlocks K 0 0 E * upperBlockShear X + H +
      Matrix.fromBlocks 0 0 0 Z) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [hDet]
    exact hPivotDet.mul hSquareDet
  have hLog : Real.log ‖(lowerBlockShear Y * Matrix.fromBlocks K 0 0 E * upperBlockShear X + H +
      Matrix.fromBlocks 0 0 0 Z).det‖ = Real.log ‖(K + H.submatrix Sum.inl Sum.inl).det‖ +
        Real.log ‖(Z + (E + pivotExposedCorrection K X Y H)).det‖ := by
    rw [hDet, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hPivotDet.ne_zero)
      (norm_ne_zero_iff.mpr hSquareDet.ne_zero)]
  have hBack : Z + (E + pivotExposedCorrection K X Y H) - (Z + pivotExposedCorrection K X Y H) = E := by abel
  have hE := graphLogVolume_sub_le (Z + (E + pivotExposedCorrection K X Y H))
    (Z + pivotExposedCorrection K X Y H)
  rw [hBack] at hE
  have hAdd := graphLogVolume_add_le Z (pivotExposedCorrection K X Y H)
  rw [Fintype.card_fin] at hAdd
  have hIdentity := inverse_graphLogVolume_identity (Z + (E + pivotExposedCorrection K X Y H)) hSquare
  refine ⟨hFull, ?_⟩
  rw [hLog]
  nlinarith

end PeriodicBands
