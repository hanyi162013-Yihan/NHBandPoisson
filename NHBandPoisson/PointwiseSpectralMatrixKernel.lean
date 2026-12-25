module

public import NHBandPoisson.DiagonalSpectralSlice
public import Mathlib.Probability.Kernel.Composition.Prod

/-! Normalize the diagonal Kac–Rice fiber at each eigenvalue and project
it to the constrained band matrix. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def pinnedDiagonalSampleKernel
    (O : (OffDiagonalEntry W ℓ → ℂ) → BandMatrix W ℓ) (hO : Measurable O) (i : Site W ℓ) :
    Kernel ℂ (PinnedDiagonalSample i) :=
  ⟨normalizedDensityMeasure (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) (0,0),
    measurable_normalizedDensityMeasure (measurable_pinnedDiagonalSliceDensity O hO i) _⟩

theorem isMarkovKernel_pinnedDiagonalSampleKernel
    (O : (OffDiagonalEntry W ℓ → ℂ) → BandMatrix W ℓ) (hO : Measurable O) (i : Site W ℓ)
    (hTop : ∀ z,densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z≠⊤) :
    IsMarkovKernel (pinnedDiagonalSampleKernel O hO i) :=
  ⟨fun z ↦ isProbabilityMeasure_normalizedDensityMeasure _ (hTop z)⟩

noncomputable def pinnedDiagonalMatrixKernel
    (O : (OffDiagonalEntry W ℓ → ℂ) → BandMatrix W ℓ) (hO : Measurable O) (i : Site W ℓ) :
    Kernel ℂ (BandMatrix W ℓ) :=
  (Kernel.id ×ₖ pinnedDiagonalSampleKernel O hO i).map (pinnedDiagonalFiberMatrix O i)

theorem isMarkovKernel_pinnedDiagonalMatrixKernel
    (O : (OffDiagonalEntry W ℓ → ℂ) → BandMatrix W ℓ) (hO : Measurable O) (i : Site W ℓ)
    (hTop : ∀ z,densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z≠⊤) :
    IsMarkovKernel (pinnedDiagonalMatrixKernel O hO i) := by
  let : IsMarkovKernel (pinnedDiagonalSampleKernel O hO i) :=
    isMarkovKernel_pinnedDiagonalSampleKernel O hO i hTop
  unfold pinnedDiagonalMatrixKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_pinnedDiagonalFiberMatrix O hO i)

theorem lintegral_pinnedDiagonalMatrixKernel
    (O : (OffDiagonalEntry W ℓ → ℂ) → BandMatrix W ℓ) (hO : Measurable O) (i : Site W ℓ)
    (hTop : ∀ z,densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z≠⊤)
    (z : ℂ) {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ p,pinnedDiagonalSliceDensity O i (z,p)*H (z,pinnedDiagonalFiberMatrix O i (z,p))
        ∂pinnedDiagonalSliceSource i)=
      densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z*
        ∫⁻ A,H (z,A) ∂pinnedDiagonalMatrixKernel O hO i z := by
  let : IsMarkovKernel (pinnedDiagonalSampleKernel O hO i) :=
    isMarkovKernel_pinnedDiagonalSampleKernel O hO i hTop
  let M := pinnedDiagonalFiberMatrix O i
  let G (p : ℂ × PinnedDiagonalSample i) := H (z,M p)
  have hM : Measurable M := measurable_pinnedDiagonalFiberMatrix O hO i
  have hG : Measurable G := hH.comp (measurable_const.prodMk hM)
  have hHz : Measurable (fun A : BandMatrix W ℓ ↦ H (z,A)) := hH.comp
    (measurable_const.prodMk measurable_id)
  have hGz : Measurable (fun p : PinnedDiagonalSample i ↦ G (z,p)) :=
    hG.comp (measurable_const.prodMk measurable_id)
  unfold pinnedDiagonalMatrixKernel
  rw [Kernel.lintegral_map _ hM _ hHz]
  change _=densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z*
    (∫⁻ p,G p ∂(Kernel.id ×ₖ pinnedDiagonalSampleKernel O hO i) z)
  rw [Kernel.lintegral_id_prod hG]
  exact lintegral_density_eq_partition_mul _ (measurable_pinnedDiagonalSliceDensity O hO i) (hTop z) hGz

theorem ringPinnedDiagonalSlicePartition_ne_top (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) (z : ℂ) :
    densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity assembleOffDiagonal i) z≠⊤ := by
  rw [pinnedDiagonalSlicePartition_eq_ringDensity hW hℓ]
  exact finiteRingDensity_ne_top hW (by omega) z

theorem openPinnedDiagonalSlicePartition_ne_top (hW : 0<W) (hℓ : 0<ℓ) (i : Site W ℓ) (z : ℂ) :
    densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity assembleOpenOffDiagonal i) z≠⊤ := by
  rw [pinnedDiagonalSlicePartition_eq_openDensity hW hℓ]
  exact finiteOpenDensity_ne_top hW hℓ z

/-- Pointwise periodic matrix law, formed from the exact diagonal chart
at the prescribed eigenvalue. -/
noncomputable def ringPointwiseSpectralMatrixKernel (i : Site W ℓ) : Kernel ℂ (BandMatrix W ℓ) :=
  pinnedDiagonalMatrixKernel assembleOffDiagonal (continuous_assembleOffDiagonal W ℓ).measurable i

/-- Pointwise open matrix law with the same pinned chart and the ordinary
open off-diagonal Gaussian law. -/
noncomputable def openPointwiseSpectralMatrixKernel (i : Site W ℓ) : Kernel ℂ (BandMatrix W ℓ) :=
  pinnedDiagonalMatrixKernel assembleOpenOffDiagonal (continuous_assembleOpenOffDiagonal W ℓ).measurable i

theorem isMarkovKernel_ringPointwiseSpectralMatrixKernel (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) :
    IsMarkovKernel (ringPointwiseSpectralMatrixKernel i) :=
  isMarkovKernel_pinnedDiagonalMatrixKernel _ _ i (ringPinnedDiagonalSlicePartition_ne_top hW hℓ i)

theorem isMarkovKernel_openPointwiseSpectralMatrixKernel (hW : 0<W) (hℓ : 0<ℓ) (i : Site W ℓ) :
    IsMarkovKernel (openPointwiseSpectralMatrixKernel i) :=
  isMarkovKernel_pinnedDiagonalMatrixKernel _ _ i (openPinnedDiagonalSlicePartition_ne_top hW hℓ i)

end NHBandPoisson
