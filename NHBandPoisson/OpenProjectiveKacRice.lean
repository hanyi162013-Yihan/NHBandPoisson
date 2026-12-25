module

public import NHBandPoisson.OpenProjectiveRegression
public import NHBandPoisson.MeanSpectralDensity

/-! Exact open-path Kac–Rice density after Gaussian regression in all
rows, in the same projective chart as the periodic model. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ENNReal NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def openProjectiveActionWeight (v : BandVector W ℓ) (z : ℂ) : ℝ≥0∞ :=
  (∏ r : Site W ℓ, circularGaussianDensity
    (gaussianRowActionVariance ((6*(W:ℝ≥0))⁻¹) (openProjectiveRowCoefficients v r)) z) *
    ENNReal.ofReal ((∏ r, ‖v r‖^2)⁻¹)

noncomputable def openProjectiveConditionedMatrix (v : BandVector W ℓ) (z : ℂ)
    (b : OpenKernelRows W ℓ) : BandMatrix W ℓ :=
  assembleOpenKernelRowsFull (fun r ↦ gaussianRowAtAction (openProjectiveRowCoefficients v r) z (b r))

noncomputable def openProjectiveJacobian (i : Site W ℓ) (x : BandVector W ℓ)
    (b : OpenKernelRows W ℓ) : ℂ :=
  (pinnedResidualJacobianMatrix (openProjectiveConditionedMatrix (pinnedVector i x) (x i) b) i x).det

set_option maxHeartbeats 1200000 in
theorem openPinnedIntensityWeight_eq_gaussianRegression (hW : 0<W) (i : Site W ℓ)
    {x : BandVector W ℓ} (hx : x∈pinnedDomain i) :
    (∫⁻ b, pinnedIntensityWeight (assembleOpenOffDiagonal b) i x ∂offDiagonalLaw W ℓ)=
      openProjectiveActionWeight (pinnedVector i x) (x i)*
        ∫⁻ y, ENNReal.ofReal (‖openProjectiveJacobian i x y‖^2) ∂openKernelRowsLaw W ℓ := by
  let v := pinnedVector i x
  let z := x i
  let p := openKernelDiagonalLabel (W:=W) (ℓ:=ℓ)
  let a := openProjectiveRowCoefficients v
  let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
  let C := ENNReal.ofReal ((∏ r, ‖v r‖^2)⁻¹)
  let F (y : OpenKernelRows W ℓ) :=
    ENNReal.ofReal (‖(pinnedResidualJacobianMatrix (assembleOpenKernelRowsFull y) i x).det‖^2)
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
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    (((continuous_pinnedResidualJacobianMatrix i).comp
      (continuous_assembleOpenKernelRowsFull.prodMk continuous_const)).matrix_det.norm.pow 2).measurable
  have hP : Measurable P := measurable_pi_iff.mpr fun r ↦
    (((continuous_solvedGaussianRow (a r) (p r)).comp (continuous_const.prodMk continuous_id)).measurable.comp
      (measurable_pi_apply r))
  have hD : Measurable D := Finset.measurable_fun_prod _ fun r _ ↦
    (measurable_circularGaussianDensity σ).comp (measurable_const.sub
      ((continuous_gaussianOffPinAction (a r) (p r)).measurable.comp (measurable_pi_apply r)))
  have hG : Measurable G := hD.mul (hF.comp hP)
  have hPoint (b : OffDiagonalEntry W ℓ → ℂ) :
      pinnedIntensityWeight (assembleOpenOffDiagonal b) i x=C*G (T b) := by
    have h1 (r : Site W ℓ) : pinnedDiagonal (assembleOpenOffDiagonal b) i x r=
        z-gaussianOffPinAction (a r) (p r) (T b r) := pinnedDiagonal_eq_openProjectiveSolvedDiagonal i x b r
    have h2 : pinnedMatrix (assembleOpenOffDiagonal b) i x=assembleOpenKernelRowsFull (P (T b)) :=
      pinnedMatrix_eq_openProjectiveSolvedRows i x b
    unfold pinnedIntensityWeight diagonalDensity G D F C
    simp_rw [h1,hEntry,h2]
    rw [div_eq_inv_mul,ENNReal.ofReal_mul (by positivity)]
    ac_rfl
  simp_rw [hPoint]
  have hGT : Measurable (fun b : OffDiagonalEntry W ℓ → ℂ ↦ G (T b)) := hG.comp hT.measurable
  have hUse : (∫⁻ b, G (T b) ∂offDiagonalLaw W ℓ)=∫⁻ y, G y ∂ν := hT.lintegral_comp hG
  rw [lintegral_const_mul _ hGT,hUse]
  have h := lintegral_pinnedGaussianRows_eq_regression hσ a p ha (fun _ ↦ z) hF
  change (∫⁻ y, G y ∂ν)=
    (∏ r, circularGaussianDensity (gaussianRowActionVariance σ (a r)) z)*
      ∫⁻ y, ENNReal.ofReal (‖openProjectiveJacobian i x y‖^2) ∂openKernelRowsLaw W ℓ at h
  rw [h]
  let D₀ := ∏ r, circularGaussianDensity (gaussianRowActionVariance σ (a r)) z
  let J := ∫⁻ y, ENNReal.ofReal (‖openProjectiveJacobian i x y‖^2) ∂openKernelRowsLaw W ℓ
  change C*(D₀*J)=(D₀*C)*J
  ac_rfl

noncomputable def expectedOpenPinnedSquaredJacobian (i : Site W ℓ) (x : BandVector W ℓ) : ℝ≥0∞ :=
  ∫⁻ b, ENNReal.ofReal (‖openProjectiveJacobian i x b‖^2) ∂openKernelRowsLaw W ℓ

set_option maxHeartbeats 1000000 in
theorem lintegral_open_eigenvalue_pinnedIntensity (hW : 0<W) (i : Site W ℓ)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂expectedSpectrum (openMatrixLaw W ℓ))=
     ∫⁻ x in pinnedDomain i, ∫⁻ b,
        pinnedIntensityWeight (assembleOpenOffDiagonal b) i x*f (x i) ∂offDiagonalLaw W ℓ := by
  let H (p : BandMatrix W ℓ × BandVector W ℓ) := f (p.2 i)
  have hT : Measurable (fun p : BandMatrix W ℓ × BandVector W ℓ ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hH : Measurable H := hf.comp hT
  rw [lintegral_expectedSpectrum _ hf]
  simpa only [H,pinnedCoordinates_at_pin,indexedRightEigenpair] using
    (lintegral_open_matrixMarkedPinnedDensity hW i hH)

set_option maxHeartbeats 1000000 in
theorem lintegral_open_eigenvalue_kacRice (hW : 0<W) (i : Site W ℓ)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂expectedSpectrum (openMatrixLaw W ℓ))=
      ∫⁻ x in pinnedDomain i, openProjectiveActionWeight (pinnedVector i x) (x i)*
        expectedOpenPinnedSquaredJacobian i x*f (x i) := by
  rw [lintegral_open_eigenvalue_pinnedIntensity hW i hf]
  have hPoint (x : BandVector W ℓ) (hx : x∈pinnedDomain i) :
      (∫⁻ b, pinnedIntensityWeight (assembleOpenOffDiagonal b) i x*f (x i) ∂offDiagonalLaw W ℓ)=
        openProjectiveActionWeight (pinnedVector i x) (x i)*expectedOpenPinnedSquaredJacobian i x*f (x i) := by
    let K (b : OffDiagonalEntry W ℓ → ℂ) := pinnedIntensityWeight (assembleOpenOffDiagonal b) i x
    let T (b : OffDiagonalEntry W ℓ → ℂ) : BandMatrix W ℓ × BandVector W ℓ :=
      (assembleOpenOffDiagonal b,x)
    have hT : Measurable T := (continuous_assembleOpenOffDiagonal W ℓ).measurable.prodMk measurable_const
    have hK : Measurable K := by
      change Measurable ((fun p : BandMatrix W ℓ × BandVector W ℓ ↦ pinnedIntensityWeight p.1 i p.2) ∘ T)
      exact (measurable_pinnedIntensityWeight i).comp hT
    change (∫⁻ b, K b*f (x i) ∂offDiagonalLaw W ℓ)=_
    rw [lintegral_mul_const _ hK]
    have hR : (∫⁻ b, K b ∂offDiagonalLaw W ℓ)=
        openProjectiveActionWeight (pinnedVector i x) (x i)*expectedOpenPinnedSquaredJacobian i x :=
      openPinnedIntensityWeight_eq_gaussianRegression hW i (x := x) hx
    exact congrArg (fun u : ℝ≥0∞ ↦ u*f (x i)) hR
  exact lintegral_congr_ae ((ae_restrict_mem (measurableSet_pinnedDomain i)).mono hPoint)

end NHBandPoisson
