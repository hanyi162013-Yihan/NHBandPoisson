module

public import NHBandPoisson.RingCutAugmentedTrace
public import NHBandPoisson.SpectralBoundaryNull

/-! The two augmented configurations for opening a ring into a path. -/

@[expose] public section

open MeasureTheory Metric
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ h : ℕ}

def ringCutAugmentedSourceSizes (ℓ h : ℕ) : Fin 3 → ℕ :=
  Fin.cases ℓ fun _ ↦ 2*h

def ringCutAugmentedTargetSizes (ℓ h : ℕ) : Fin 2 → ℕ :=
  Fin.cases ℓ fun _ ↦ 2*h+2*h

noncomputable def ringCutAugmentedSource (hr : 2*h+2*h<ℓ)
    (A : BandMatrix W ℓ) (i : Fin 3) : BandMatrix W (ringCutAugmentedSourceSizes ℓ h i) := by
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · exact A
  · exact (cutPeriodicWrap A).submatrix (ringCutSuffixEmbedding W hr) (ringCutSuffixEmbedding W hr)
  · exact (cutPeriodicWrap A).submatrix (ringCutPrefixEmbedding W hr) (ringCutPrefixEmbedding W hr)
  · exfalso; omega

noncomputable def ringCutAugmentedTarget [NeZero ℓ] (hr : 2*h+2*h<ℓ) (hh : 0<h)
    (A : BandMatrix W ℓ) (i : Fin 2) : BandMatrix W (ringCutAugmentedTargetSizes ℓ h i) := by
  rcases i with ⟨_ | _ | i, hi⟩
  · exact cutPeriodicWrap A
  · exact A.submatrix (ringCutCollarEmbedding W hr hh) (ringCutCollarEmbedding W hr hh)
  · exfalso; omega

theorem measurable_ringCutAugmentedSource (hr : 2*h+2*h<ℓ) (i : Fin 3) :
    Measurable (fun A : BandMatrix W ℓ ↦ ringCutAugmentedSource hr A i) := by
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · exact measurable_id
  · exact ((measurePreserving_openIntervalRestriction W (ℓ-2*h) (by omega : ℓ-2*h+2*h≤ℓ)).comp
      (measurePreserving_cutPeriodicWrap W ℓ)).measurable
  · exact ((measurePreserving_openIntervalRestriction W 0 (by omega : 0+2*h≤ℓ)).comp
      (measurePreserving_cutPeriodicWrap W ℓ)).measurable
  · omega

theorem measurePreserving_ringCutAugmentedTarget [NeZero ℓ] (hr : 2*h+2*h<ℓ) (hh : 0<h) (i : Fin 2) :
    MeasurePreserving (fun A : BandMatrix W ℓ ↦ ringCutAugmentedTarget hr hh A i)
      (matrixLaw W ℓ) (openMatrixLaw W (ringCutAugmentedTargetSizes ℓ h i)) := by
  rcases i with ⟨_ | _ | i, hi⟩
  · exact measurePreserving_cutPeriodicWrap W ℓ
  · exact measurePreserving_ringArcRestriction W (ringCutCollarStart hr hh) hr
  · omega

theorem ae_ringCutAugmentedSource_eigenvalues_avoid_set (hW : 0<W)
    (hr : 2*h+2*h<ℓ) (hh : 0<h) {S : Set ℂ} (hS : MeasurableSet S) (hNull : (volume : Measure ℂ) S=0) :
    ∀ᵐ A ∂matrixLaw W ℓ, ∀ i j, orderedEigenvalues (ringCutAugmentedSource hr A i) j∉S := by
  rw [ae_all_iff]
  intro i
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · exact ae_ring_eigenvalues_notMem_null hW (by omega : 0<ℓ) hS hNull
  · exact ((measurePreserving_openIntervalRestriction W (ℓ-2*h) (by omega : ℓ-2*h+2*h≤ℓ)).comp
      (measurePreserving_cutPeriodicWrap W ℓ)).quasiMeasurePreserving.ae
      (ae_open_eigenvalues_notMem_null hW (by omega : 0<2*h) hS hNull)
  · exact ((measurePreserving_openIntervalRestriction W 0 (by omega : 0+2*h≤ℓ)).comp
      (measurePreserving_cutPeriodicWrap W ℓ)).quasiMeasurePreserving.ae
      (ae_open_eigenvalues_notMem_null hW (by omega : 0<2*h) hS hNull)
  · omega

theorem ae_ringCutAugmentedSource_eigenvalues_avoid_sphere (hW : 0<W)
    (hr : 2*h+2*h<ℓ) (hh : 0<h) (z : ℂ) (R : ℝ) :
    ∀ᵐ A ∂matrixLaw W ℓ, ∀ i j, orderedEigenvalues (ringCutAugmentedSource hr A i) j∉sphere z R :=
  ae_ringCutAugmentedSource_eigenvalues_avoid_set hW hr hh isClosed_sphere.measurableSet (Measure.addHaar_sphere _ z R)

theorem ae_ringCutAugmentedTarget_eigenvalues_avoid_set [NeZero ℓ] (hW : 0<W)
    (hr : 2*h+2*h<ℓ) (hh : 0<h) {S : Set ℂ} (hS : MeasurableSet S) (hNull : (volume : Measure ℂ) S=0) :
    ∀ᵐ A ∂matrixLaw W ℓ, ∀ i j, orderedEigenvalues (ringCutAugmentedTarget hr hh A i) j∉S := by
  rw [ae_all_iff]
  intro i
  have hPos : 0<ringCutAugmentedTargetSizes ℓ h i := by
    rcases i with ⟨_ | _ | i, hi⟩
    · change 0<ℓ; omega
    · change 0<2*h+2*h; omega
    · omega
  exact (measurePreserving_ringCutAugmentedTarget hr hh i).quasiMeasurePreserving.ae
    (ae_open_eigenvalues_notMem_null hW hPos hS hNull)

theorem ae_ringCutAugmentedTarget_eigenvalues_avoid_sphere [NeZero ℓ] (hW : 0<W)
    (hr : 2*h+2*h<ℓ) (hh : 0<h) (z : ℂ) (R : ℝ) :
    ∀ᵐ A ∂matrixLaw W ℓ, ∀ i j, orderedEigenvalues (ringCutAugmentedTarget hr hh A i) j∉sphere z R :=
  ae_ringCutAugmentedTarget_eigenvalues_avoid_set hW hr hh isClosed_sphere.measurableSet (Measure.addHaar_sphere _ z R)

end NHBandPoisson
