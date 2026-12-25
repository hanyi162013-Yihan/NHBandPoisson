module

public import NHBandPoisson.PointwiseSpectralMatrixKernel

/-! The pointwise diagonal-fiber version disintegrates the full spectral
intensity against arbitrary matrix-dependent tests. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

set_option maxHeartbeats 1800000 in
theorem lintegral_pinnedDiagonalSlice_eq_chartIntegral
    (O : (OffDiagonalEntry W ℓ → ℂ) → BandMatrix W ℓ) (hO : Measurable O) (i : Site W ℓ)
    {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ z,∫⁻ p,pinnedDiagonalSliceDensity O i (z,p)*H (z,pinnedDiagonalFiberMatrix O i (z,p))
        ∂pinnedDiagonalSliceSource i)=
      ((W*ℓ:ℕ):ℝ≥0∞)⁻¹*∫⁻ x in pinnedDomain i,∫⁻ b,
        pinnedIntensityWeight (O b) i x*H (x i,pinnedMatrix (O b) i x) ∂offDiagonalLaw W ℓ := by
  let e := pinnedSpectralCoordinate i
  let C := (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)
  let μ := (volume : Measure (PinnedFreeCoordinates i)).restrict (pinnedFreeDomain i)
  let ν := offDiagonalLaw W ℓ
  let X := BandVector W ℓ × (OffDiagonalEntry W ℓ → ℂ)
  let K (p : X) := pinnedIntensityWeight (O p.2) i p.1*H (p.1 i,pinnedMatrix (O p.2) i p.1)
  let J (x : BandVector W ℓ) := ∫⁻ b,K (x,b) ∂ν
  let U (p : ℂ × PinnedFreeCoordinates i) := J (e.symm p)
  have hT : Measurable (fun p : X ↦ (O p.2,p.1)) :=
    (hO.comp measurable_snd).prodMk measurable_fst
  have hM : Measurable (fun p : X ↦ pinnedMatrix (O p.2) i p.1) :=
    (measurable_pinnedMatrix_joint i).comp hT
  have hK : Measurable K := ((measurable_pinnedIntensityWeight i).comp hT).mul
    (hH.comp (((measurable_pi_apply i).comp measurable_fst).prodMk hM))
  have hJ : Measurable J := hK.lintegral_prod_right'
  have hU : Measurable U := hJ.comp e.symm.measurable
  let D := pinnedDiagonalSliceDensity O i
  let M := pinnedDiagonalFiberMatrix O i
  let A (p : ℂ × PinnedDiagonalSample i) := D p*H (p.1,M p)
  have hA : Measurable A := (measurable_pinnedDiagonalSliceDensity O hO i).mul
    (hH.comp (measurable_fst.prodMk (measurable_pinnedDiagonalFiberMatrix O hO i)))
  have hPoint (z : ℂ) : (∫⁻ p,A (z,p) ∂pinnedDiagonalSliceSource i)=
      C*(∫⁻ y,U (z,y) ∂μ) := by
    have hAz : Measurable (fun p : PinnedDiagonalSample i ↦ A (z,p)) :=
      hA.comp (measurable_const.prodMk measurable_id)
    have hUz : Measurable (fun y : PinnedFreeCoordinates i ↦ U (z,y)) :=
      hU.comp (measurable_const.prodMk measurable_id)
    unfold pinnedDiagonalSliceSource
    rw [lintegral_prod _ hAz.aemeasurable,← lintegral_const_mul _ hUz]
    apply lintegral_congr
    intro y
    let x := e.symm (z,y)
    have hx : x i=z := pinnedSpectralCoordinate_symm_pin i z y
    have hKx : Measurable (fun b : OffDiagonalEntry W ℓ → ℂ ↦ K (x,b)) :=
      hK.comp (measurable_const.prodMk measurable_id)
    have he (b : OffDiagonalEntry W ℓ → ℂ) : A (z,y,b)=C*K (x,b) := by
      change (C*pinnedIntensityWeight (O b) i x)*H (z,pinnedMatrix (O b) i x)=
        C*(pinnedIntensityWeight (O b) i x*H (x i,pinnedMatrix (O b) i x))
      rw [hx,mul_assoc]
    simp_rw [he]
    exact lintegral_const_mul _ hKx
  change (∫⁻ z,∫⁻ p,A (z,p) ∂pinnedDiagonalSliceSource i)=C*(∫⁻ x in pinnedDomain i,J x)
  simp_rw [hPoint]
  rw [lintegral_const_mul _ hU.lintegral_prod_right',← lintegral_prod _ hU.aemeasurable]
  have hMP := (measurePreserving_pinnedSpectralCoordinate_restrict i).symm e
  exact congrArg (fun q : ℝ≥0∞ ↦ C*q) (hMP.lintegral_comp hJ)

theorem lintegral_ringPointwiseSpectralMatrixKernel (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ)
    {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ A,∑ j,H (orderedEigenvalues A j,A) ∂matrixLaw W ℓ)=
      ∫⁻ z,finiteRingDensity W ℓ z*∫⁻ A,H (z,A) ∂ringPointwiseSpectralMatrixKernel i z := by
  let G (p : BandMatrix W ℓ × BandVector W ℓ) := H (p.2 i,p.1)
  have hG : Measurable G := hH.comp (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst)
  have hEq (A : BandMatrix W ℓ) (j : Fin (Fintype.card (Site W ℓ))) :
      G (A,pinnedCoordinates i (indexedRightEigenpair j A))=H (orderedEigenvalues A j,A) := by
    dsimp only [G]
    rw [pinnedCoordinates_at_pin]
    rfl
  have h := lintegral_matrixMarkedPinnedDensity hW hℓ i hG
  simp_rw [hEq] at h
  rw [h,← lintegral_pinnedDiagonalSlice_eq_chartIntegral _ (continuous_assembleOffDiagonal W ℓ).measurable i hH]
  apply lintegral_congr
  intro z
  rw [lintegral_pinnedDiagonalMatrixKernel _ (continuous_assembleOffDiagonal W ℓ).measurable i
    (ringPinnedDiagonalSlicePartition_ne_top hW hℓ i) z hH,
    pinnedDiagonalSlicePartition_eq_ringDensity hW hℓ]
  rfl

theorem lintegral_openPointwiseSpectralMatrixKernel (hW : 0<W) (hℓ : 0<ℓ) (i : Site W ℓ)
    {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ A,∑ j,H (orderedEigenvalues A j,A) ∂openMatrixLaw W ℓ)=
      ∫⁻ z,finiteOpenDensity W ℓ z*∫⁻ A,H (z,A) ∂openPointwiseSpectralMatrixKernel i z := by
  let G (p : BandMatrix W ℓ × BandVector W ℓ) := H (p.2 i,p.1)
  have hG : Measurable G := hH.comp (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst)
  have hEq (A : BandMatrix W ℓ) (j : Fin (Fintype.card (Site W ℓ))) :
      G (A,pinnedCoordinates i (indexedRightEigenpair j A))=H (orderedEigenvalues A j,A) := by
    dsimp only [G]
    rw [pinnedCoordinates_at_pin]
    rfl
  have h := lintegral_open_matrixMarkedPinnedDensity hW i hG
  simp_rw [hEq] at h
  rw [h,← lintegral_pinnedDiagonalSlice_eq_chartIntegral _ (continuous_assembleOpenOffDiagonal W ℓ).measurable i hH]
  apply lintegral_congr
  intro z
  rw [lintegral_pinnedDiagonalMatrixKernel _ (continuous_assembleOpenOffDiagonal W ℓ).measurable i
    (openPinnedDiagonalSlicePartition_ne_top hW hℓ i) z hH,
    pinnedDiagonalSlicePartition_eq_openDensity hW hℓ]
  rfl

end NHBandPoisson
