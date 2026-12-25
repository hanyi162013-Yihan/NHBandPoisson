module

public import NHBandPoisson.PointwiseRowAveraging

/-! On the constrained matrix slice, the realized right line is the
normalized line of the free vector in the diagonal Kac–Rice chart. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

private theorem pinnedDiagonalRightLine_eq_of_regular
    (O : (OffDiagonalEntry W ℓ→ℂ)→BandMatrix W ℓ) (i : Site W ℓ) (z : ℂ)
    (p : PinnedDiagonalSample i) (hp : p.1∈pinnedFreeDomain i)
    (hReg : (z,pinnedDiagonalFiberMatrix O i (z,p))∈boxSpectralRegularSet W ℓ) :
    let A := pinnedDiagonalFiberMatrix O i (z,p)
    (pinnedAdjugateEigenlinePair i (A-z • 1)).1=
      lineProjector (unitLineRepresentative (ringFiberVector i p.1)) := by
  intro A
  let x := pinnedDiagonalSpectralParameter i (z,p)
  let v := ringFiberVector i p.1
  have hv : pinnedVector i x=v := pinnedVector_symm_spectral_eq_ringFiberVector i z p.1
  have hz : x i=z := pinnedSpectralCoordinate_symm_pin i z p.1
  have hx : x∈pinnedDomain i := by
    change ∀ j,pinnedVector i x j≠0
    rw [hv]
    exact hp
  have hV : v≠0 := by
    intro he
    exact (hp i) (congrFun he i)
  have hE : RightEigenpair A z v := by
    have h := pinnedMatrix_rightEigenpair (O p.2) i hx
    change RightEigenpair A (x i) (pinnedVector i x) at h
    rwa [hz,hv] at h
  have hU : RightEigenpair A z (unitLineRepresentative v) := by
    let c : ℂ := (((Real.sqrt (totalMass v))⁻¹:ℝ):ℂ)
    change A *ᵥ (c • v)=z • (c • v)
    rw [Matrix.mulVec_smul,show A *ᵥ v=z • v from hE,smul_comm]
  obtain ⟨w,hw,hW,hP⟩ := (isRight_and_left_lineMark_pinnedAdjugateEigenlinePair_of_regular A z i hReg).1
  rw [hP]
  exact rightEigenpair_lineProjector_unique hReg.1 hw (totalMass_unitLineRepresentative hV) hW hU

theorem lintegral_pinnedDiagonalMatrixKernel_rightLine
    (O : (OffDiagonalEntry W ℓ→ℂ)→BandMatrix W ℓ) (hO : Measurable O) (i : Site W ℓ)
    (hTop : ∀ z,densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z≠⊤)
    (z : ℂ) (hPos : densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z≠0)
    (hReg : ∀ᵐ A ∂pinnedDiagonalMatrixKernel O hO i z,(z,A)∈boxSpectralRegularSet W ℓ)
    {F : BandMatrix W ℓ→ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p,pinnedDiagonalSliceDensity O i (z,p)*F (lineProjector (unitLineRepresentative (ringFiberVector i p.1)))
      ∂pinnedDiagonalSliceSource i)=
      densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z*
        ∫⁻ A,F (pinnedAdjugateEigenlinePair i (A-z • 1)).1 ∂pinnedDiagonalMatrixKernel O hO i z := by
  let H (p : ℂ × BandMatrix W ℓ) := F (jointEigenlineMatrixMark i p).1.1
  have hH : Measurable H := hF.comp ((measurable_jointEigenlineMatrixMark i).fst.fst)
  let T (A : BandMatrix W ℓ) : ℂ × BandMatrix W ℓ := (z,A)
  have hT : Measurable T := measurable_const.prodMk measurable_id
  have hS : MeasurableSet (T ⁻¹' boxSpectralRegularSet W ℓ) := hT (measurableSet_boxSpectralRegularSet W ℓ)
  have hChart := (ae_pinnedDiagonalMatrixKernel_mem_iff O hO i hTop z hPos hS).mp hReg
  have hFree : ∀ᵐ p ∂pinnedDiagonalSliceSource i,p.1∈pinnedFreeDomain i :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (measurableSet_pinnedFreeDomain i))
  change _=densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z*
    ∫⁻ A,H (z,A) ∂pinnedDiagonalMatrixKernel O hO i z
  rw [← lintegral_pinnedDiagonalMatrixKernel O hO i hTop z hH]
  apply lintegral_congr_ae
  filter_upwards [hChart,hFree] with p hp hFreep
  by_cases he : pinnedDiagonalSliceDensity O i (z,p)=0
  · rw [he,zero_mul,zero_mul]
  · have h := pinnedDiagonalRightLine_eq_of_regular O i z p hFreep (hp he)
    change pinnedDiagonalSliceDensity O i (z,p)*F (lineProjector (unitLineRepresentative (ringFiberVector i p.1)))=
      pinnedDiagonalSliceDensity O i (z,p)*F
        (pinnedAdjugateEigenlinePair i (pinnedDiagonalFiberMatrix O i (z,p)-z • 1)).1
    rw [h]

theorem lintegral_pinnedDiagonalSlice_first
    (O : (OffDiagonalEntry W ℓ→ℂ)→BandMatrix W ℓ) (hO : Measurable O) (i : Site W ℓ) (z : ℂ)
    {J G : PinnedFreeCoordinates i→ℝ≥0∞} (hG : Measurable G)
    (hJ : ∀ y∈pinnedFreeDomain i,
      (∫⁻ b,pinnedDiagonalSliceDensity O i (z,y,b) ∂offDiagonalLaw W ℓ)=J y) :
    (∫⁻ p,pinnedDiagonalSliceDensity O i (z,p)*G p.1 ∂pinnedDiagonalSliceSource i)=
      ∫⁻ y in pinnedFreeDomain i,J y*G y := by
  let D := pinnedDiagonalSliceDensity O i
  let T (p : PinnedDiagonalSample i) : ℂ × PinnedDiagonalSample i := (z,p)
  have hT : Measurable T := measurable_const.prodMk measurable_id
  have hD : Measurable (fun p : PinnedDiagonalSample i ↦ D (z,p)) := by
    change Measurable (D ∘ T)
    exact (measurable_pinnedDiagonalSliceDensity O hO i).comp hT
  have hF : Measurable (fun p : PinnedDiagonalSample i ↦ D (z,p)*G p.1) :=
    hD.mul (hG.comp measurable_fst)
  unfold pinnedDiagonalSliceSource
  rw [lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_pinnedFreeDomain i)] with y hy
  let S (b : OffDiagonalEntry W ℓ→ℂ) : PinnedDiagonalSample i := (y,b)
  have hS : Measurable S := measurable_const.prodMk measurable_id
  have hDz : Measurable (fun b : OffDiagonalEntry W ℓ→ℂ ↦ D (z,y,b)) := hD.comp hS
  rw [lintegral_mul_const _ hDz,hJ y hy]

end NHBandPoisson
