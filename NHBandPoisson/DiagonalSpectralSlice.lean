module

public import NHBandPoisson.RingPointwiseProfileIntegral
public import NHBandPoisson.OpenPointwiseProfileLaw
public import NHBandPoisson.JointEigenpairIntensity

/-! A full spectral matrix law from the pinned diagonal chart, with its
normalizing constant identified pointwise for both box laws. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

abbrev PinnedDiagonalSample (i : Site W ℓ) :=
  PinnedFreeCoordinates i × (OffDiagonalEntry W ℓ → ℂ)

noncomputable def pinnedDiagonalSliceSource (i : Site W ℓ) : Measure (PinnedDiagonalSample i) :=
  ((volume : Measure (PinnedFreeCoordinates i)).restrict (pinnedFreeDomain i)).prod (offDiagonalLaw W ℓ)

instance (i : Site W ℓ) : SFinite (pinnedDiagonalSliceSource i) := by
  let : SigmaFinite (volume : Measure (PinnedFreeCoordinates i)) := by
    change SigmaFinite (Measure.pi (fun _ : DeletedSite i ↦ (volume : Measure ℂ)))
    infer_instance
  unfold pinnedDiagonalSliceSource
  infer_instance

noncomputable def pinnedDiagonalSpectralParameter (i : Site W ℓ) (p : ℂ × PinnedDiagonalSample i) :
    BandVector W ℓ :=
  (pinnedSpectralCoordinate i).symm (p.1,p.2.1)

theorem measurable_pinnedDiagonalSpectralParameter (i : Site W ℓ) :
    Measurable (pinnedDiagonalSpectralParameter i) :=
  (pinnedSpectralCoordinate i).symm.measurable.comp (measurable_fst.prodMk measurable_snd.fst)

noncomputable def pinnedDiagonalSliceDensity
    (O : (OffDiagonalEntry W ℓ → ℂ) → BandMatrix W ℓ) (i : Site W ℓ)
    (p : ℂ × PinnedDiagonalSample i) : ℝ≥0∞ :=
  ((W*ℓ:ℕ):ℝ≥0∞)⁻¹*pinnedIntensityWeight (O p.2.2) i (pinnedDiagonalSpectralParameter i p)

theorem measurable_pinnedDiagonalSliceDensity
    (O : (OffDiagonalEntry W ℓ → ℂ) → BandMatrix W ℓ) (hO : Measurable O) (i : Site W ℓ) :
    Measurable (pinnedDiagonalSliceDensity O i) :=
  ((measurable_pinnedIntensityWeight i).comp ((hO.comp measurable_snd.snd).prodMk
    (measurable_pinnedDiagonalSpectralParameter i))).const_mul _

noncomputable def pinnedDiagonalFiberMatrix
    (O : (OffDiagonalEntry W ℓ → ℂ) → BandMatrix W ℓ) (i : Site W ℓ)
    (p : ℂ × PinnedDiagonalSample i) : BandMatrix W ℓ :=
  pinnedMatrix (O p.2.2) i (pinnedDiagonalSpectralParameter i p)

theorem measurable_pinnedDiagonalFiberMatrix
    (O : (OffDiagonalEntry W ℓ → ℂ) → BandMatrix W ℓ) (hO : Measurable O) (i : Site W ℓ) :
    Measurable (pinnedDiagonalFiberMatrix O i) :=
  (measurable_pinnedMatrix_joint i).comp ((hO.comp measurable_snd.snd).prodMk
    (measurable_pinnedDiagonalSpectralParameter i))

set_option maxHeartbeats 1000000 in
theorem pinnedDiagonalSlicePartition_eq_ringDensity (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) (z : ℂ) :
    densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity assembleOffDiagonal i) z=
      finiteRingDensity W ℓ z := by
  let D := pinnedDiagonalSliceDensity (assembleOffDiagonal (W:=W) (ℓ:=ℓ)) i
  let F := ringLineFiberIntegrand i z
  let T (p : PinnedDiagonalSample i) : ℂ × PinnedDiagonalSample i := (z,p)
  have hT : Measurable T := measurable_const.prodMk measurable_id
  have hD₀ : Measurable D := measurable_pinnedDiagonalSliceDensity _ (continuous_assembleOffDiagonal W ℓ).measurable i
  have hD : Measurable (fun p : PinnedDiagonalSample i ↦ D (z,p)) := by
    change Measurable (D ∘ T)
    exact hD₀.comp hT
  have hF : Measurable F := measurable_ringLineFiberIntegrand i z
  let μ : Measure (PinnedFreeCoordinates i) := (volume : Measure (PinnedFreeCoordinates i)).restrict (pinnedFreeDomain i)
  let ν := offDiagonalLaw W ℓ
  let η := rowsLaw W ℓ
  have hDL : (∫⁻ p,D (z,p) ∂μ.prod ν)=∫⁻ y,∫⁻ b,D (z,y,b) ∂ν ∂μ :=
    lintegral_prod (fun p ↦ D (z,p)) hD.aemeasurable
  have hFL : (∫⁻ p,F p ∂μ.prod η)=∫⁻ y,∫⁻ b,F (y,b) ∂η ∂μ :=
    lintegral_prod F hF.aemeasurable
  calc
    _ = ∫⁻ p,D (z,p) ∂μ.prod ν := rfl
    _ = ∫⁻ p,F p ∂μ.prod η := ?_
    _ = ringKacRiceDensity i z := rfl
    _ = finiteRingDensity W ℓ z := congrFun (ringKacRiceDensity_eq_finiteRingDensity hW hℓ i) z
  rw [hDL,hFL]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_pinnedFreeDomain i)] with y hy
  let x := pinnedDiagonalSpectralParameter i (z,y,0)
  have hX : x∈pinnedDomain i := by
    change ∀ j,pinnedVector i ((pinnedSpectralCoordinate i).symm (z,y)) j≠0
    rw [pinnedVector_symm_spectral_eq_ringFiberVector]
    exact hy
  let U (b : OffDiagonalEntry W ℓ → ℂ) : BandMatrix W ℓ × BandVector W ℓ :=
    (assembleOffDiagonal b,x)
  let K (p : BandMatrix W ℓ × BandVector W ℓ) := pinnedIntensityWeight p.1 i p.2
  have hU : Measurable U := (continuous_assembleOffDiagonal W ℓ).measurable.prodMk measurable_const
  have hK : Measurable K := measurable_pinnedIntensityWeight i
  have hM : Measurable (fun b : OffDiagonalEntry W ℓ → ℂ ↦
      pinnedIntensityWeight (assembleOffDiagonal b) i x) := by
    change Measurable (K ∘ U)
    exact hK.comp hU
  change (∫⁻ b,((W*ℓ:ℕ):ℝ≥0∞)⁻¹*pinnedIntensityWeight (assembleOffDiagonal b) i x ∂offDiagonalLaw W ℓ)=
    ∫⁻ b,ringLineFiberIntegrand i z (y,b) ∂rowsLaw W ℓ
  rw [lintegral_const_mul _ hM,pinnedIntensityWeight_eq_gaussianRegression hW i hX]
  exact (lintegral_ringLineFiber_rows hW (by omega) i z y hy).symm

set_option maxHeartbeats 1000000 in
theorem pinnedDiagonalSlicePartition_eq_openDensity (hW : 0<W) (hℓ : 0<ℓ) (i : Site W ℓ) (z : ℂ) :
    densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity assembleOpenOffDiagonal i) z=
      finiteOpenDensity W ℓ z := by
  let D := pinnedDiagonalSliceDensity (assembleOpenOffDiagonal (W:=W) (ℓ:=ℓ)) i
  let F := openKacRiceIntegrand i z
  let V (p : PinnedDiagonalSample i) : ℂ × PinnedDiagonalSample i := (z,p)
  have hV : Measurable V := measurable_const.prodMk measurable_id
  have hD₀ : Measurable D := measurable_pinnedDiagonalSliceDensity _ (continuous_assembleOpenOffDiagonal W ℓ).measurable i
  have hD : Measurable (fun p : PinnedDiagonalSample i ↦ D (z,p)) := by
    change Measurable (D ∘ V)
    exact hD₀.comp hV
  let T (p : OpenEigenlineFiber i) : OpenEigenlineFiber i × ℂ := (p,z)
  have hT : Measurable T := measurable_id.prodMk measurable_const
  let B (p : OpenEigenlineFiber i × ℂ) := openKacRiceIntegrand i p.2 p.1
  have hB : Measurable B := measurable_openKacRiceIntegrand i
  have hF : Measurable F := by
    change Measurable (B ∘ T)
    exact hB.comp hT
  let μ : Measure (PinnedFreeCoordinates i) := (volume : Measure (PinnedFreeCoordinates i)).restrict (pinnedFreeDomain i)
  let ν := offDiagonalLaw W ℓ
  let η := openKernelRowsLaw W ℓ
  have hDL : (∫⁻ p,D (z,p) ∂μ.prod ν)=∫⁻ y,∫⁻ b,D (z,y,b) ∂ν ∂μ :=
    lintegral_prod (fun p ↦ D (z,p)) hD.aemeasurable
  have hFL : (∫⁻ p,F p ∂μ.prod η)=∫⁻ y,∫⁻ b,F (y,b) ∂η ∂μ :=
    lintegral_prod F hF.aemeasurable
  calc
    _ = ∫⁻ p,D (z,p) ∂μ.prod ν := rfl
    _ = ∫⁻ p,F p ∂μ.prod η := ?_
    _ = openKacRiceDensity i z := rfl
    _ = finiteOpenDensity W ℓ z := congrFun (openKacRiceDensity_eq_finiteOpenDensity hW hℓ i) z
  rw [hDL,hFL]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_pinnedFreeDomain i)] with y hy
  let x := pinnedDiagonalSpectralParameter i (z,y,0)
  have hX : x∈pinnedDomain i := by
    change ∀ j,pinnedVector i ((pinnedSpectralCoordinate i).symm (z,y)) j≠0
    rw [pinnedVector_symm_spectral_eq_ringFiberVector]
    exact hy
  have hz : x i=z := pinnedSpectralCoordinate_symm_pin i z y
  let U (b : OffDiagonalEntry W ℓ → ℂ) : BandMatrix W ℓ × BandVector W ℓ :=
    (assembleOpenOffDiagonal b,x)
  let K (p : BandMatrix W ℓ × BandVector W ℓ) := pinnedIntensityWeight p.1 i p.2
  have hU : Measurable U := (continuous_assembleOpenOffDiagonal W ℓ).measurable.prodMk measurable_const
  have hK : Measurable K := measurable_pinnedIntensityWeight i
  have hM : Measurable (fun b : OffDiagonalEntry W ℓ → ℂ ↦
      pinnedIntensityWeight (assembleOpenOffDiagonal b) i x) := by
    change Measurable (K ∘ U)
    exact hK.comp hU
  change (∫⁻ b,((W*ℓ:ℕ):ℝ≥0∞)⁻¹*pinnedIntensityWeight (assembleOpenOffDiagonal b) i x ∂offDiagonalLaw W ℓ)=
    ∫⁻ b,openKacRiceIntegrand i z (y,b) ∂openKernelRowsLaw W ℓ
  rw [lintegral_const_mul _ hM,openPinnedIntensityWeight_eq_gaussianRegression hW i hX,hz]
  exact (lintegral_openKacRiceIntegrand_rows hW i z y hy).symm

end NHBandPoisson
