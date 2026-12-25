module

public import NHBandPoisson.OpenCutAugmentedTrace
public import NHBandPoisson.SpectralBoundaryNull

/-! The two augmented configurations for one cut of an open path.
Both are represented as families of three restrictions. -/

@[expose] public section

open MeasureTheory Metric
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W L M h : ℕ}

def openCutAugmentedSourceSizes (L M h : ℕ) : Fin 3 → ℕ :=
  Fin.cases (L+M) fun _ ↦ 2*h

def openCutAugmentedTargetSizes (L M h : ℕ) : Fin 3 → ℕ :=
  Fin.cases L (Fin.cases M fun _ ↦ 2*h+2*h)

noncomputable def openCutAugmentedSource (hL : 2*h≤L)
    (hM : 2*h≤M) (A : BandMatrix W (L+M)) (i : Fin 3) :
    BandMatrix W (openCutAugmentedSourceSizes L M h i) := by
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · exact A
  · exact (A.submatrix (pathSplitLeftEmbedding W L M) (pathSplitLeftEmbedding W L M)).submatrix
      (openCutLeftCollarEmbedding W hL) (openCutLeftCollarEmbedding W hL)
  · exact (A.submatrix (pathSplitRightEmbedding W L M) (pathSplitRightEmbedding W L M)).submatrix
      (openCutRightCollarEmbedding W hM) (openCutRightCollarEmbedding W hM)
  · exfalso; omega

noncomputable def openCutAugmentedTarget (hL : 2*h≤L)
    (hM : 2*h≤M) (A : BandMatrix W (L+M)) (i : Fin 3) :
    BandMatrix W (openCutAugmentedTargetSizes L M h i) := by
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · exact A.submatrix (pathSplitLeftEmbedding W L M) (pathSplitLeftEmbedding W L M)
  · exact A.submatrix (pathSplitRightEmbedding W L M) (pathSplitRightEmbedding W L M)
  · exact A.submatrix (openCutCollarEmbedding W hL hM) (openCutCollarEmbedding W hL hM)
  · exfalso; omega

theorem measurePreserving_openCutAugmentedSource (hL : 2*h≤L) (hM : 2*h≤M) (i : Fin 3) :
    MeasurePreserving (fun A : BandMatrix W (L+M) ↦ openCutAugmentedSource hL hM A i)
      (openMatrixLaw W (L+M)) (openMatrixLaw W (openCutAugmentedSourceSizes L M h i)) := by
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · exact MeasurePreserving.id (openMatrixLaw W (L+M))
  · exact (measurePreserving_openIntervalRestriction W (L-2*h) (by omega : L-2*h+2*h≤L)).comp
      (measurePreserving_openIntervalRestriction W 0 (by omega : 0+L≤L+M))
  · exact (measurePreserving_openIntervalRestriction W 0 (by omega : 0+2*h≤M)).comp
      (measurePreserving_openIntervalRestriction W L (le_refl (L+M)))
  · omega

theorem measurePreserving_openCutAugmentedTarget (hL : 2*h≤L) (hM : 2*h≤M) (i : Fin 3) :
    MeasurePreserving (fun A : BandMatrix W (L+M) ↦ openCutAugmentedTarget hL hM A i)
      (openMatrixLaw W (L+M)) (openMatrixLaw W (openCutAugmentedTargetSizes L M h i)) := by
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · exact measurePreserving_openIntervalRestriction W 0 (by omega : 0+L≤L+M)
  · exact measurePreserving_openIntervalRestriction W L (le_refl (L+M))
  · exact measurePreserving_openIntervalRestriction W (L-2*h) (by omega : L-2*h+(2*h+2*h)≤L+M)
  · omega

theorem ae_openCutAugmentedSource_eigenvalues_avoid_set (hW : 0<W) (hh : 0<h)
    (hL : 2*h≤L) (hM : 2*h≤M) {S : Set ℂ} (hS : MeasurableSet S) (hNull : (volume : Measure ℂ) S=0) :
    ∀ᵐ A ∂openMatrixLaw W (L+M), ∀ i j, orderedEigenvalues (openCutAugmentedSource hL hM A i) j∉S := by
  rw [ae_all_iff]
  intro i
  have h : 0<openCutAugmentedSourceSizes L M h i := by
    rcases i with ⟨_ | _ | _ | i, hi⟩
    · change 0<L+M; omega
    · change 0<2*h; omega
    · change 0<2*h; omega
    · omega
  exact (measurePreserving_openCutAugmentedSource hL hM i).quasiMeasurePreserving.ae
    (ae_open_eigenvalues_notMem_null hW h hS hNull)

theorem ae_openCutAugmentedSource_eigenvalues_avoid_sphere (hW : 0<W) (hh : 0<h)
    (hL : 2*h≤L) (hM : 2*h≤M) (z : ℂ) (R : ℝ) :
    ∀ᵐ A ∂openMatrixLaw W (L+M), ∀ i j, orderedEigenvalues (openCutAugmentedSource hL hM A i) j∉sphere z R :=
  ae_openCutAugmentedSource_eigenvalues_avoid_set hW hh hL hM isClosed_sphere.measurableSet (Measure.addHaar_sphere _ z R)

theorem ae_openCutAugmentedTarget_eigenvalues_avoid_set (hW : 0<W) (hh : 0<h)
    (hL : 2*h≤L) (hM : 2*h≤M) {S : Set ℂ} (hS : MeasurableSet S) (hNull : (volume : Measure ℂ) S=0) :
    ∀ᵐ A ∂openMatrixLaw W (L+M), ∀ i j, orderedEigenvalues (openCutAugmentedTarget hL hM A i) j∉S := by
  rw [ae_all_iff]
  intro i
  have h : 0<openCutAugmentedTargetSizes L M h i := by
    rcases i with ⟨_ | _ | _ | i, hi⟩
    · change 0<L; omega
    · change 0<M; omega
    · change 0<2*h+2*h; omega
    · omega
  exact (measurePreserving_openCutAugmentedTarget hL hM i).quasiMeasurePreserving.ae
    (ae_open_eigenvalues_notMem_null hW h hS hNull)

theorem ae_openCutAugmentedTarget_eigenvalues_avoid_sphere (hW : 0<W) (hh : 0<h)
    (hL : 2*h≤L) (hM : 2*h≤M) (z : ℂ) (R : ℝ) :
    ∀ᵐ A ∂openMatrixLaw W (L+M), ∀ i j, orderedEigenvalues (openCutAugmentedTarget hL hM A i) j∉sphere z R :=
  ae_openCutAugmentedTarget_eigenvalues_avoid_set hW hh hL hM isClosed_sphere.measurableSet (Measure.addHaar_sphere _ z R)

end NHBandPoisson
