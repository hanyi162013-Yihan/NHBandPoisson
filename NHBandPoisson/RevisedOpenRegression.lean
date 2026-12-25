module

public import NHBandPoisson.RevisedOpenNoncritical
public import NHBandPoisson.RowMarkedJacobianNumerator
public import NHBandPoisson.AdjugatePinnedMass

/-! Exact change of variables for an arbitrary continuous observable
replacing the squared Jacobian at the pinned Gaussian constraint. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Matrix

namespace NHBandPoisson.RevisedOpen

variable {W ℓ : ℕ}

theorem regression (hW : 0 < W) (i : Site W ℓ)
    {x : BandVector W ℓ} (hx : x ∈ pinnedDomain i) {U : BandMatrix W ℓ → ℝ≥0∞}
    (hU : Measurable U) :
    (∫⁻ b, ENNReal.ofReal ((∏ r, ‖pinnedVector i x r‖^2)⁻¹) *
      (diagonalDensity W ℓ (pinnedDiagonal (assembleOpenOffDiagonal b) i x) *
        U (pinnedMatrix (assembleOpenOffDiagonal b) i x)) ∂offDiagonalLaw W ℓ) =
      openProjectiveActionWeight (pinnedVector i x) (x i) *
        ∫⁻ y, U (openProjectiveConditionedMatrix (pinnedVector i x) (x i) y)
          ∂openKernelRowsLaw W ℓ := by
  let A := ENNReal.ofReal ((∏ r, ‖pinnedVector i x r‖^2)⁻¹)
  let v := pinnedVector i x
  let z := x i
  let p := openKernelDiagonalLabel (W:=W) (ℓ:=ℓ)
  let a := openProjectiveRowCoefficients v
  let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
  let C := ENNReal.ofReal ((∏ r, ‖v r‖^2)⁻¹)
  let F (y : OpenKernelRows W ℓ) :=
    U (assembleOpenKernelRowsFull y)
  let P (y : OpenProjectiveOffRows W ℓ) : OpenKernelRows W ℓ :=
    fun r ↦ solvedGaussianRow (a r) (p r) z (y r)
  let D (y : OpenProjectiveOffRows W ℓ) :=
    ∏ r, circularGaussianDensity σ (z-gaussianOffPinAction (a r) (p r) (y r))
  let G (y : OpenProjectiveOffRows W ℓ) := D y*F (P y)
  let ν := Measure.pi (fun r : Site W ℓ ↦ Measure.pi (fun _ : RowOffPin (p r) ↦ entryLaw W))
  let T := openProjectiveOffRowsOfSample (W:=W) (ℓ:=ℓ)
  have hT : MeasurePreserving T (offDiagonalLaw W ℓ) ν := measurePreserving_openProjectiveOffRowsOfSample
  have hσ : 0<σ := by unfold σ; positivity
  have hEntry (w : ℂ) : entryDensity W w=circularGaussianDensity σ w := by
    unfold entryDensity σ
    rw [mul_comm]
  have ha (r : Site W ℓ) : a r (p r)=1 := openProjectiveRowCoefficients_diag v r (hx r)
  have hF : Measurable F := hU.comp continuous_assembleOpenKernelRowsFull.measurable
  have hP : Measurable P := measurable_pi_iff.mpr fun r ↦
    (((continuous_solvedGaussianRow (a r) (p r)).comp (continuous_const.prodMk continuous_id)).measurable.comp
      (measurable_pi_apply r))
  have hD : Measurable D := Finset.measurable_fun_prod _ fun r _ ↦
    (measurable_circularGaussianDensity σ).comp (measurable_const.sub
      ((continuous_gaussianOffPinAction (a r) (p r)).measurable.comp (measurable_pi_apply r)))
  have hG : Measurable G := hD.mul (hF.comp hP)
  have hPoint (b : OffDiagonalEntry W ℓ → ℂ) :
      A * (diagonalDensity W ℓ (pinnedDiagonal (assembleOpenOffDiagonal b) i x) *
        U (pinnedMatrix (assembleOpenOffDiagonal b) i x)) = C*G (T b) := by
    have h1 (r : Site W ℓ) : pinnedDiagonal (assembleOpenOffDiagonal b) i x r=
        z-gaussianOffPinAction (a r) (p r) (T b r) := pinnedDiagonal_eq_openProjectiveSolvedDiagonal i x b r
    have h2 : pinnedMatrix (assembleOpenOffDiagonal b) i x=assembleOpenKernelRowsFull (P (T b)) :=
      pinnedMatrix_eq_openProjectiveSolvedRows i x b
    unfold A diagonalDensity G D F C
    simp_rw [h1,hEntry,h2]
    rfl
  unfold A at hPoint
  simp_rw [hPoint]
  have hGT : Measurable (fun b : OffDiagonalEntry W ℓ → ℂ ↦ G (T b)) := hG.comp hT.measurable
  have hUse : (∫⁻ b, G (T b) ∂offDiagonalLaw W ℓ)=∫⁻ y, G y ∂ν := hT.lintegral_comp hG
  rw [lintegral_const_mul _ hGT,hUse]
  have h := lintegral_pinnedGaussianRows_eq_regression hσ a p ha (fun _ ↦ z) hF
  change (∫⁻ y, G y ∂ν)=
    (∏ r, circularGaussianDensity (gaussianRowActionVariance σ (a r)) z)*
      ∫⁻ y, U (openProjectiveConditionedMatrix v z y) ∂openKernelRowsLaw W ℓ at h
  rw [h]
  let D₀ := ∏ r, circularGaussianDensity (gaussianRowActionVariance σ (a r)) z
  let J := ∫⁻ y, U (openProjectiveConditionedMatrix v z y) ∂openKernelRowsLaw W ℓ
  change C*(D₀*J)=(D₀*C)*J
  ac_rfl

set_option maxHeartbeats 1300000 in
theorem lintegral_regression
    (hW : 0<W) (hL₀ : 0<ℓ)
    {M : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hM : Measurable M)
    (G : ℂ → BandMatrix W ℓ → ℝ) (hG : ∀ z,Continuous (G z))
    (hEq : let i := firstBandSite hW hL₀
      ∀ (A : BandMatrix W ℓ) (x : BandVector W ℓ),
        A *ᵥ pinnedVector i x=x i • pinnedVector i x →
        (pinnedResidualJacobianMatrix A i x).det≠0 →
        ENNReal.ofReal (‖(pinnedResidualJacobianMatrix A i x).det‖^2)*M (x i,A)=ENNReal.ofReal (G (x i) A))
    {F : BandVector W ℓ → ℝ≥0∞} (hF : Measurable F) :
    let i := firstBandSite hW hL₀
    (∫⁻ A,∑ j : Fin (Fintype.card (Site W ℓ)),
      M (orderedEigenvalues A j,A)*F (pinnedCoordinates i (indexedRightEigenpair j A)) ∂openMatrixLaw W ℓ)=
      ∫⁻ x in pinnedDomain i,openProjectiveActionWeight (pinnedVector i x) (x i)*
        (∫⁻ y,ENNReal.ofReal (G (x i) (openProjectiveConditionedMatrix (pinnedVector i x) (x i) y)) ∂openKernelRowsLaw W ℓ)*F x ∂volume := by
  intro i
  let H (p : BandMatrix W ℓ × BandVector W ℓ) := M (p.2 i,p.1)*F p.2
  have hPair : Measurable (fun p : BandMatrix W ℓ × BandVector W ℓ ↦ (p.2 i,p.1)) :=
    ((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst
  have hH : Measurable H := (hM.comp hPair).mul (hF.comp measurable_snd)
  have hTest (A : BandMatrix W ℓ) (j : Fin (Fintype.card (Site W ℓ))) :
      M (orderedEigenvalues A j,A)*F (pinnedCoordinates i (indexedRightEigenpair j A))=
        H (A,pinnedCoordinates i (indexedRightEigenpair j A)) := by
    dsimp only [H]
    rw [pinnedCoordinates_at_pin]
    rfl
  simp_rw [hTest]
  rw [lintegral_open_matrixMarkedPinnedDensity hW i hH]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_pinnedDomain i)] with x hx
  let v := pinnedVector i x
  let U (A : BandMatrix W ℓ) := ENNReal.ofReal (G (x i) A)
  have hU : Measurable U := ENNReal.measurable_ofReal.comp (hG (x i)).measurable
  rw [← regression hW i hx hU]
  have hN : 0≤(∏ j,‖v j‖^2)⁻¹ := inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  have hD : Measurable (fun b : OffDiagonalEntry W ℓ → ℂ ↦
      ENNReal.ofReal ((∏ j,‖v j‖^2)⁻¹)*
        (diagonalDensity W ℓ (pinnedDiagonal (assembleOpenOffDiagonal b) i x)*U (pinnedMatrix (assembleOpenOffDiagonal b) i x))) := by
    let T (b : OffDiagonalEntry W ℓ → ℂ) := (assembleOpenOffDiagonal b,x)
    have hT : Measurable T := (continuous_assembleOpenOffDiagonal W ℓ).measurable.prodMk measurable_const
    have h₁ : Measurable (fun b : OffDiagonalEntry W ℓ → ℂ ↦ pinnedDiagonal (assembleOpenOffDiagonal b) i x) :=
      (measurable_pinnedDiagonal_joint i).comp hT
    have h₂ : Measurable (fun b : OffDiagonalEntry W ℓ → ℂ ↦ pinnedMatrix (assembleOpenOffDiagonal b) i x) :=
      (measurable_pinnedMatrix_joint i).comp hT
    exact ((measurable_diagonalDensity W ℓ).comp h₁ |>.mul (hU.comp h₂)).const_mul _
  rw [← lintegral_mul_const _ hD]
  apply lintegral_congr_ae
  filter_upwards [ae_open_noncritical hW hL₀ x hx] with b hb
  let O := assembleOpenOffDiagonal b
  let P := pinnedMatrix O i x
  let A := ENNReal.ofReal ((∏ j,‖v j‖^2)⁻¹)
  let D := diagonalDensity W ℓ (pinnedDiagonal O i x)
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

end NHBandPoisson.RevisedOpen
