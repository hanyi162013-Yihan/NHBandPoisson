module

public import NHBandPoisson.MatrixMarkedPinnedDensity
public import NHBandPoisson.KacRice

/-! A continuous polynomial upper bound for the marked Jacobian can
be integrated on the exact Gaussian constraint fiber. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

set_option maxHeartbeats 950000 in
theorem lintegral_matrixMarkedPinned_le_regression (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ)
    {M : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hM : Measurable M)
    (G : ℂ → BandMatrix W ℓ → ℝ) (hG : ∀ z, Continuous (G z)) (hG₀ : ∀ z A, 0≤G z A)
    (hBound : ∀ (A : BandMatrix W ℓ) (x : BandVector W ℓ),
      A *ᵥ pinnedVector i x=x i • pinnedVector i x →
      ENNReal.ofReal (‖(pinnedResidualJacobianMatrix A i x).det‖^2)*M (x i,A)≤ENNReal.ofReal (G (x i) A))
    {F : BandVector W ℓ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ A, ∑ j : Fin (Fintype.card (Site W ℓ)),
      M (orderedEigenvalues A j,A)*F (pinnedCoordinates i (indexedRightEigenpair j A)) ∂matrixLaw W ℓ)≤
      ∫⁻ x in pinnedDomain i, rowActionDensity (pinnedVector i x) (x i • pinnedVector i x)*
        (∫⁻ y, ENNReal.ofReal (G (x i) (conditionedMatrix (pinnedVector i x)
          (x i • pinnedVector i x) y)) ∂rowsLaw W ℓ)*F x ∂volume := by
  let H (p : BandMatrix W ℓ × BandVector W ℓ) := M (p.2 i,p.1)*F p.2
  have hPair : Measurable (fun p : BandMatrix W ℓ × BandVector W ℓ ↦ (p.2 i,p.1)) :=
    ((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst
  have hH : Measurable H := (hM.comp hPair).mul (hF.comp measurable_snd)
  have hEq (A : BandMatrix W ℓ) (j : Fin (Fintype.card (Site W ℓ))) :
      M (orderedEigenvalues A j,A)*F (pinnedCoordinates i (indexedRightEigenpair j A))=
        H (A,pinnedCoordinates i (indexedRightEigenpair j A)) := by
    dsimp only [H]
    rw [pinnedCoordinates_at_pin]
    rfl
  simp_rw [hEq]
  rw [lintegral_matrixMarkedPinnedDensity hW hℓ i hH]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_pinnedDomain i)] with x hx
  let v := pinnedVector i x
  let s := x i • v
  let U (A : BandMatrix W ℓ) := ENNReal.ofReal (G (x i) A)
  have hU : Measurable U := ENNReal.measurable_ofReal.comp (hG (x i)).measurable
  have hA : actionDensityFromDiagonal v U s=actionDensityFromRegression v U s :=
    congrFun (actionDensity_eq_of_nonnegContinuous hW v hx (hG (x i)) (hG₀ (x i))) s
  have hFibre : actionDensityFromRegression v U s =
      rowActionDensity v s*(∫⁻ y, U (conditionedMatrix v s y) ∂rowsLaw W ℓ) := rfl
  rw [← hFibre,← hA]
  unfold actionDensityFromDiagonal
  have hC (b : OffDiagonalEntry W ℓ → ℂ) :
      completeDiagonal (assembleOffDiagonal b) v s=pinnedDiagonal (assembleOffDiagonal b) i x :=
    completeDiagonal_eq_pinnedDiagonal _ _ hx
  have hA' (b : OffDiagonalEntry W ℓ → ℂ) :
      matrixWithAction (assembleOffDiagonal b) v s=pinnedMatrix (assembleOffDiagonal b) i x := by
    unfold matrixWithAction pinnedMatrix
    rw [hC]
  simp_rw [hC,hA']
  have hN : 0≤(∏ j, ‖v j‖^2)⁻¹ := inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  have hD : Measurable (fun b : OffDiagonalEntry W ℓ → ℂ ↦
      ENNReal.ofReal ((∏ j, ‖v j‖^2)⁻¹)*
        (diagonalDensity W ℓ (pinnedDiagonal (assembleOffDiagonal b) i x)*U (pinnedMatrix (assembleOffDiagonal b) i x))) := by
    let T (b : OffDiagonalEntry W ℓ → ℂ) := (assembleOffDiagonal b,x)
    have hT : Measurable T := (continuous_assembleOffDiagonal W ℓ).measurable.prodMk measurable_const
    have h₁ : Measurable (fun b : OffDiagonalEntry W ℓ → ℂ ↦ pinnedDiagonal (assembleOffDiagonal b) i x) :=
      (measurable_pinnedDiagonal_joint i).comp hT
    have h₂ : Measurable (fun b : OffDiagonalEntry W ℓ → ℂ ↦ pinnedMatrix (assembleOffDiagonal b) i x) :=
      (measurable_pinnedMatrix_joint i).comp hT
    exact ((measurable_diagonalDensity W ℓ).comp h₁ |>.mul (hU.comp h₂)).const_mul _
  rw [← lintegral_mul_const _ hD]
  apply lintegral_mono
  intro b
  let O := assembleOffDiagonal b
  let P := pinnedMatrix O i x
  let A := ENNReal.ofReal ((∏ j, ‖v j‖^2)⁻¹)
  let D := diagonalDensity W ℓ (pinnedDiagonal O i x)
  let J := ENNReal.ofReal (‖(pinnedResidualJacobianMatrix P i x).det‖^2)
  change pinnedIntensityWeight O i x*(M (x i,P)*F x)≤A*(D*U P)*F x
  have hP : P *ᵥ v=x i • v := pinnedMatrix_rightEigenpair O i hx
  have h := hBound P x hP
  change J*M (x i,P)≤U P at h
  have hWgt : pinnedIntensityWeight O i x=D*(A*J) := by
    unfold pinnedIntensityWeight A J D v
    rw [div_eq_inv_mul,ENNReal.ofReal_mul hN]
    change A*J*D=D*(A*J)
    ac_rfl
  rw [hWgt]
  calc
    _ = A*(D*(J*M (x i,P)))*F x := by ac_rfl
    _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' le_rfl h)) le_rfl

end NHBandPoisson
