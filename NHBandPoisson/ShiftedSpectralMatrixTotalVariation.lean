module

public import NHBandPoisson.PointwiseSpectralKernelCanonical
public import NHBandPoisson.NormalizedDensityTotalVariationLimit
public import NHBandPoisson.MeasureTotalVariationMapProduct

/-! Total variation continuity of pointwise matrix laws after subtracting
the prescribed eigenvalue. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Topology

namespace NHBandPoisson

variable {W L : ℕ}

def shiftedSpectralMatrixLaw (K : Kernel ℂ (BandMatrix W L)) (z : ℂ) :
    Measure (BandMatrix W L) :=
  (K z).map (fun A ↦ A-z • 1)

theorem shifted_pinnedDiagonalMatrixKernel_eq_map_sample
    (O : (OffDiagonalEntry W L → ℂ) → BandMatrix W L) (hO : Measurable O) (i : Site W L)
    (hTop : ∀ z, densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z ≠ ⊤)
    (z : ℂ) :
    shiftedSpectralMatrixLaw (pinnedDiagonalMatrixKernel O hO i) z =
      (pinnedDiagonalSampleKernel O hO i z).map (fun p ↦ pinnedDiagonalFiberMatrix O i (0,p)) := by
  let _ := isMarkovKernel_pinnedDiagonalSampleKernel O hO i hTop
  let M := pinnedDiagonalFiberMatrix O i
  let T (A : BandMatrix W L) := A-z • 1
  have hM : Measurable M := measurable_pinnedDiagonalFiberMatrix O hO i
  have hT : Measurable T := (continuous_id.sub continuous_const).measurable
  have hM₀ : Measurable (fun p : PinnedDiagonalSample i ↦ M (0,p)) :=
    hM.comp (measurable_const.prodMk measurable_id)
  apply Measure.ext_of_lintegral
  intro f hf
  rw [shiftedSpectralMatrixLaw,lintegral_map hf hT,pinnedDiagonalMatrixKernel]
  change (∫⁻ A, (f ∘ T) A ∂((Kernel.id ×ₖ pinnedDiagonalSampleKernel O hO i).map M) z) =
    ∫⁻ A, f A ∂(pinnedDiagonalSampleKernel O hO i z).map (fun p ↦ M (0,p))
  rw [Kernel.lintegral_map _ hM _ (hf.comp hT),lintegral_map hf hM₀]
  change (∫⁻ p, (f ∘ T ∘ M) p ∂(Kernel.id ×ₖ pinnedDiagonalSampleKernel O hO i) z) = _
  rw [Kernel.lintegral_id_prod (hf.comp (hT.comp hM))]
  simp only [Function.comp_apply, T, M, pinnedDiagonalFiberMatrix_sub_smul]

theorem tendsto_tvDist_pinnedDiagonalSampleKernel_spectral_at (hW : 0 < W) (hL : 0 < L)
    (O : (OffDiagonalEntry W L → ℂ) → BandMatrix W L) (hO : Measurable O) (i : Site W L)
    (hTop : ∀ z, densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z ≠ ⊤)
    (hPos : ∀ z, densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z ≠ 0)
    (hC : Continuous (densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i)))
    (z₀ : ℂ) :
    Tendsto (fun z ↦ tvDist (pinnedDiagonalSampleKernel O hO i z) (pinnedDiagonalSampleKernel O hO i z₀))
      (𝓝 z₀) (𝓝 0) := by
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro z hz
  exact tendsto_tvDist_normalizedDensityMeasure_of_ae_tendsto (pinnedDiagonalSliceSource i)
    (pinnedDiagonalSliceDensity O i) (measurable_pinnedDiagonalSliceDensity O hO i) (0,0) z z₀
    (fun n ↦ ⟨hPos (z n), hTop (z n)⟩) ⟨hPos z₀,hTop z₀⟩ ((hC.tendsto z₀).comp hz)
    (Eventually.of_forall fun p ↦ ((continuous_pinnedDiagonalSliceDensity hW hL O i p).tendsto z₀).comp hz)

theorem tendsto_tvDist_shifted_pinnedDiagonalMatrixKernel_spectral_at (hW : 0 < W) (hL : 0 < L)
    (O : (OffDiagonalEntry W L → ℂ) → BandMatrix W L) (hO : Measurable O) (i : Site W L)
    (hTop : ∀ z, densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z ≠ ⊤)
    (hPos : ∀ z, densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z ≠ 0)
    (hC : Continuous (densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i)))
    (z₀ : ℂ) :
    Tendsto (fun z ↦ tvDist (shiftedSpectralMatrixLaw (pinnedDiagonalMatrixKernel O hO i) z)
      (shiftedSpectralMatrixLaw (pinnedDiagonalMatrixKernel O hO i) z₀)) (𝓝 z₀) (𝓝 0) := by
  let _ := isMarkovKernel_pinnedDiagonalSampleKernel O hO i hTop
  have hM : Measurable (fun p : PinnedDiagonalSample i ↦ pinnedDiagonalFiberMatrix O i (0,p)) :=
    (measurable_pinnedDiagonalFiberMatrix O hO i).comp (measurable_const.prodMk measurable_id)
  refine squeeze_zero' (.of_forall fun _ ↦ tvDist_nonneg) (.of_forall fun z ↦ ?_)
    (tendsto_tvDist_pinnedDiagonalSampleKernel_spectral_at hW hL O hO i hTop hPos hC z₀)
  rw [shifted_pinnedDiagonalMatrixKernel_eq_map_sample O hO i hTop,
    shifted_pinnedDiagonalMatrixKernel_eq_map_sample O hO i hTop]
  exact tvDist_map_le_of_measurable _ _ hM

theorem tendsto_tvDist_shifted_ringPointwiseSpectralMatrixKernel_spectral_at (hW : 0 < W) (hL : 4 ≤ L)
    (i : Site W L) (z₀ : ℂ) :
    Tendsto (fun z ↦ tvDist (shiftedSpectralMatrixLaw (ringPointwiseSpectralMatrixKernel i) z)
      (shiftedSpectralMatrixLaw (ringPointwiseSpectralMatrixKernel i) z₀)) (𝓝 z₀) (𝓝 0) := by
  have hL' : 0 < L := by omega
  apply tendsto_tvDist_shifted_pinnedDiagonalMatrixKernel_spectral_at hW hL' _ _ i
    (ringPinnedDiagonalSlicePartition_ne_top hW hL i)
    (fun z ↦ (ringPinnedDiagonalSlicePartition_pos hW hL i z).ne')
  have hD := ENNReal.continuous_ofReal.comp (contDiff_finiteRingDensity_toReal hW hL').continuous
  change Continuous (fun z ↦ densityPartition (pinnedDiagonalSliceSource i)
    (pinnedDiagonalSliceDensity assembleOffDiagonal i) z)
  convert hD using 1
  funext z
  exact (pinnedDiagonalSlicePartition_eq_ringDensity hW hL i z).trans
    (ENNReal.ofReal_toReal (finiteRingDensity_ne_top hW hL' z)).symm

theorem tendsto_tvDist_shifted_openPointwiseSpectralMatrixKernel_spectral_at (hW : 0 < W) (hL : 0 < L)
    (i : Site W L) (z₀ : ℂ) :
    Tendsto (fun z ↦ tvDist (shiftedSpectralMatrixLaw (openPointwiseSpectralMatrixKernel i) z)
      (shiftedSpectralMatrixLaw (openPointwiseSpectralMatrixKernel i) z₀)) (𝓝 z₀) (𝓝 0) := by
  apply tendsto_tvDist_shifted_pinnedDiagonalMatrixKernel_spectral_at hW hL _ _ i
    (openPinnedDiagonalSlicePartition_ne_top hW hL i)
    (fun z ↦ (openPinnedDiagonalSlicePartition_pos hW hL i z).ne')
  have hD := ENNReal.continuous_ofReal.comp (contDiff_finiteOpenDensity_toReal hW hL).continuous
  change Continuous (fun z ↦ densityPartition (pinnedDiagonalSliceSource i)
    (pinnedDiagonalSliceDensity assembleOpenOffDiagonal i) z)
  convert hD using 1
  funext z
  exact (pinnedDiagonalSlicePartition_eq_openDensity hW hL i z).trans
    (ENNReal.ofReal_toReal (finiteOpenDensity_ne_top hW hL z)).symm

end NHBandPoisson

