module

public import NHBandPoisson.PinnedChartNoncritical

/-! A marked polynomial numerator is integrated on the conditional
Gaussian fiber when it equals the marked Jacobian at noncritical points. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W L : ℕ}

set_option maxHeartbeats 1300000 in
theorem lintegral_matrixMarkedPinned_eq_regression_firstSite
    (hW : 0<W) (hL : 4≤L) (hL₀ : 0<L)
    {M : ℂ × BandMatrix W L → ℝ≥0∞} (hM : Measurable M)
    (G : ℂ → BandMatrix W L → ℝ) (hG : ∀ z,Continuous (G z)) (hG₀ : ∀ z A,0≤G z A)
    (hEq : let i := firstBandSite hW hL₀
      ∀ (A : BandMatrix W L) (x : BandVector W L),
        A *ᵥ pinnedVector i x=x i • pinnedVector i x →
        (pinnedResidualJacobianMatrix A i x).det≠0 →
        ENNReal.ofReal (‖(pinnedResidualJacobianMatrix A i x).det‖^2)*M (x i,A)=ENNReal.ofReal (G (x i) A))
    {F : BandVector W L → ℝ≥0∞} (hF : Measurable F) :
    let i := firstBandSite hW hL₀
    (∫⁻ A,∑ j : Fin (Fintype.card (Site W L)),
      M (orderedEigenvalues A j,A)*F (pinnedCoordinates i (indexedRightEigenpair j A)) ∂matrixLaw W L)=
      ∫⁻ x in pinnedDomain i,rowActionDensity (pinnedVector i x) (x i • pinnedVector i x)*
        (∫⁻ y,ENNReal.ofReal (G (x i) (conditionedMatrix (pinnedVector i x)
          (x i • pinnedVector i x) y)) ∂rowsLaw W L)*F x ∂volume := by
  intro i
  let H (p : BandMatrix W L × BandVector W L) := M (p.2 i,p.1)*F p.2
  have hPair : Measurable (fun p : BandMatrix W L × BandVector W L ↦ (p.2 i,p.1)) :=
    ((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst
  have hH : Measurable H := (hM.comp hPair).mul (hF.comp measurable_snd)
  have hTest (A : BandMatrix W L) (j : Fin (Fintype.card (Site W L))) :
      M (orderedEigenvalues A j,A)*F (pinnedCoordinates i (indexedRightEigenpair j A))=
        H (A,pinnedCoordinates i (indexedRightEigenpair j A)) := by
    dsimp only [H]
    rw [pinnedCoordinates_at_pin]
    rfl
  simp_rw [hTest]
  rw [lintegral_matrixMarkedPinnedDensity hW hL i hH]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_pinnedDomain i)] with x hx
  let v := pinnedVector i x
  let s := x i • v
  let U (A : BandMatrix W L) := ENNReal.ofReal (G (x i) A)
  have hU : Measurable U := ENNReal.measurable_ofReal.comp (hG (x i)).measurable
  have hA : actionDensityFromDiagonal v U s=actionDensityFromRegression v U s :=
    congrFun (actionDensity_eq_of_nonnegContinuous hW v hx (hG (x i)) (hG₀ (x i))) s
  have hFibre : actionDensityFromRegression v U s =
      rowActionDensity v s*(∫⁻ y,U (conditionedMatrix v s y) ∂rowsLaw W L) := rfl
  rw [← hFibre,← hA]
  unfold actionDensityFromDiagonal
  have hC (b : OffDiagonalEntry W L → ℂ) :
      completeDiagonal (assembleOffDiagonal b) v s=pinnedDiagonal (assembleOffDiagonal b) i x :=
    completeDiagonal_eq_pinnedDiagonal _ _ hx
  have hA' (b : OffDiagonalEntry W L → ℂ) :
      matrixWithAction (assembleOffDiagonal b) v s=pinnedMatrix (assembleOffDiagonal b) i x := by
    unfold matrixWithAction pinnedMatrix
    rw [hC]
  simp_rw [hC,hA']
  have hN : 0≤(∏ j,‖v j‖^2)⁻¹ := inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  have hD : Measurable (fun b : OffDiagonalEntry W L → ℂ ↦
      ENNReal.ofReal ((∏ j,‖v j‖^2)⁻¹)*
        (diagonalDensity W L (pinnedDiagonal (assembleOffDiagonal b) i x)*U (pinnedMatrix (assembleOffDiagonal b) i x))) := by
    let T (b : OffDiagonalEntry W L → ℂ) := (assembleOffDiagonal b,x)
    have hT : Measurable T := (continuous_assembleOffDiagonal W L).measurable.prodMk measurable_const
    have h₁ : Measurable (fun b : OffDiagonalEntry W L → ℂ ↦ pinnedDiagonal (assembleOffDiagonal b) i x) :=
      (measurable_pinnedDiagonal_joint i).comp hT
    have h₂ : Measurable (fun b : OffDiagonalEntry W L → ℂ ↦ pinnedMatrix (assembleOffDiagonal b) i x) :=
      (measurable_pinnedMatrix_joint i).comp hT
    exact ((measurable_diagonalDensity W L).comp h₁ |>.mul (hU.comp h₂)).const_mul _
  rw [← lintegral_mul_const _ hD]
  apply lintegral_congr_ae
  filter_upwards [ae_pinnedResidualJacobian_det_ne_zero_firstBandSite hW hL₀ x hx] with b hb
  let O := assembleOffDiagonal b
  let P := pinnedMatrix O i x
  let A := ENNReal.ofReal ((∏ j,‖v j‖^2)⁻¹)
  let D := diagonalDensity W L (pinnedDiagonal O i x)
  let J := ENNReal.ofReal (‖(pinnedResidualJacobianMatrix P i x).det‖^2)
  change pinnedIntensityWeight O i x*(M (x i,P)*F x)=A*(D*U P)*F x
  have hP : P *ᵥ v=x i • v := pinnedMatrix_rightEigenpair O i hx
  have h := hEq P x hP hb
  change J*M (x i,P)=U P at h
  have hWgt : pinnedIntensityWeight O i x=D*(A*J) := by
    unfold pinnedIntensityWeight A J D v
    rw [div_eq_inv_mul,ENNReal.ofReal_mul hN]
    change A*J*D=D*(A*J)
    ac_rfl
  rw [hWgt,← h]
  ac_rfl

end NHBandPoisson
