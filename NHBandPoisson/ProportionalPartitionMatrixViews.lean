module

public import NHBandPoisson.ProportionalPoissonSampleConfiguration
public import NHBandPoisson.ProportionalPartitionBorelCountLimit
public import NHBandPoisson.BandWindowConfiguration

/-! Index all eigenvalues of the two parents and each actual subpath
of the same periodic matrix. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Function
open scoped Topology ENNReal

namespace NHBandPoisson

open PlanarVagueMeasure

variable {I : Type*} [Fintype I] {W L : ℕ}

def ringOpenPartitionViewLength (P : OpenPathPartition L) (e : I ≃ P.Leaf)
    (c : Option (Option I)) : ℕ :=
  c.elim L (fun j ↦ j.elim L (fun i ↦ P.leafLength (e i)))

def ringOpenPartitionViewMatrix (P : OpenPathPartition L) (e : I ≃ P.Leaf)
    (A : BandMatrix W L) (c : Option (Option I)) : BandMatrix W (ringOpenPartitionViewLength P e c) :=
  match c with
  | none => cutPeriodicWrap A
  | some none => A
  | some (some i) => P.leafMatrix (cutPeriodicWrap A) (e i)

abbrev RingOpenPartitionViewIndex (W : ℕ) (P : OpenPathPartition L) (e : I ≃ P.Leaf)
    (c : Option (Option I)) :=
  Fin (Fintype.card (Site W (ringOpenPartitionViewLength P e c)))

def ringOpenPartitionViewEigenvalues (P : OpenPathPartition L) (e : I ≃ P.Leaf)
    (s : ℝ) (z : ℂ) (A : BandMatrix W L) (c : Option (Option I)) (j : RingOpenPartitionViewIndex W P e c) : ℂ :=
  (s:ℂ)*(orderedEigenvalues (ringOpenPartitionViewMatrix P e A c) j-z)

def ringOpenPartitionConfiguration (P : OpenPathPartition L) (e : I ≃ P.Leaf)
    (s : ℝ) (z : ℂ) (A : BandMatrix W L) : Option (Option I) → PlanarVagueMeasure :=
  withParentSpectrum (openCutConfiguration s z A) (ringPartitionConfiguration P e s z A)

theorem measurable_ringOpenPartitionConfiguration (P : OpenPathPartition L) (e : I ≃ P.Leaf)
    (s : ℝ) (z : ℂ) : Measurable (ringOpenPartitionConfiguration (W:=W) P e s z) :=
  measurable_withParentSpectrum (measurable_openCutConfiguration s z) (measurable_ringPartitionConfiguration P e s z)

theorem ofFinite_ringOpenPartitionViewEigenvalues (P : OpenPathPartition L) (e : I ≃ P.Leaf)
    (s : ℝ) (z : ℂ) (A : BandMatrix W L) (c : Option (Option I)) :
    ofFinite (ringOpenPartitionViewEigenvalues P e s z A c)=ringOpenPartitionConfiguration P e s z A c := by
  cases c with
  | none => rfl
  | some c => cases c <;> rfl

theorem OpenPathPartition.measurePreserving_labeledRingLeafMatrix (P : OpenPathPartition L)
    (e : I ≃ P.Leaf) (i : I) :
    MeasurePreserving (fun A : BandMatrix W L ↦ P.leafMatrix (cutPeriodicWrap A) (e i))
      (matrixLaw W L) (openMatrixLaw W (P.leafLength (e i))) :=
  (measurePreserving_eval (fun j ↦ openMatrixLaw W (P.leafLength j)) (e i)).comp
    (P.measurePreserving_ringLeafMatrix W)

theorem measurable_ringOpenPartitionViewEigenvalues (P : OpenPathPartition L) (e : I ≃ P.Leaf)
    (s : ℝ) (z : ℂ) (c : Option (Option I)) :
    Measurable (fun A : BandMatrix W L ↦ ringOpenPartitionViewEigenvalues P e s z A c) := by
  apply (measurable_unfoldedRingEigenvalues s z).comp
  cases c with
  | none => exact (measurePreserving_cutPeriodicWrap W L).measurable
  | some c =>
    cases c with
    | none => exact measurable_id
    | some i => exact (P.measurePreserving_labeledRingLeafMatrix e i).measurable

theorem ae_ringOpenPartitionView_windowCount_zero_of_null
    (P : OpenPathPartition L) (e : I ≃ P.Leaf) (hW : 0<W) (hL : 0<L) (hLeaf : P.minimumLength 4)
    {s : ℝ} (hs : 0<s) (z : ℂ) (c : Option (Option I)) {B : Set ℂ} (hB : MeasurableSet B) (hZero : volume B=0) :
    ∀ᵐ A ∂matrixLaw W L,finitePointWindowCount (ringOpenPartitionViewEigenvalues P e s z A c) B=0 := by
  cases c with
  | none =>
    exact (measurePreserving_cutPeriodicWrap W L).quasiMeasurePreserving.ae
      (ae_scaledOpenWindowCount_eq_zero_of_null hW hL hs z hB hZero)
  | some c =>
    cases c with
    | none => exact ae_scaledRingWindowCount_eq_zero_of_null hW hL hs z hB hZero
    | some i =>
      have hLen : 0<P.leafLength (e i) :=
        (by decide : 0<4).trans_le (P.leafLength_ge_of_minimumLength hLeaf (e i))
      exact (P.measurePreserving_labeledRingLeafMatrix e i).quasiMeasurePreserving.ae
        (ae_scaledOpenWindowCount_eq_zero_of_null hW hLen hs z hB hZero)

theorem ae_ringOpenPartitionConfiguration_measure_zero_of_null
    (P : OpenPathPartition L) (e : I ≃ P.Leaf) (hW : 0<W) (hL : 0<L) (hLeaf : P.minimumLength 4)
    {s : ℝ} (hs : 0<s) (z : ℂ) (c : Option (Option I)) {B : Set ℂ} (hB : MeasurableSet B) (hZero : volume B=0) :
    ∀ᵐ A ∂matrixLaw W L,(ringOpenPartitionConfiguration P e s z A c).measure B=0 := by
  filter_upwards [ae_ringOpenPartitionView_windowCount_zero_of_null P e hW hL hLeaf hs z c hB hZero] with A hA
  rw [← ofFinite_ringOpenPartitionViewEigenvalues,measure_ofFinite_eq_windowCount _ hB,hA,Nat.cast_zero]

theorem map_ringOpenPartitionConfiguration_windowCountVector (P : OpenPathPartition L) (e : I ≃ P.Leaf)
    (s : ℝ) (z : ℂ) {J : Type*} {B : J → Set ℂ} (hB : ∀ i,MeasurableSet (B i)) :
    (matrixLaw W L).map (familyWindowCountVector B ∘ ringOpenPartitionConfiguration P e s z)=
      (ringOpenPartitionJointLaw (W:=W) P e s z : Measure (Option (Option I) → PlanarVagueMeasure)).map
        (familyWindowCountVector B) := by
  rw [← Measure.map_map (measurable_familyWindowCountVector B hB)
    (measurable_ringOpenPartitionConfiguration P e s z)]
  rfl

theorem map_proportionalPartitionPoissonSample_windowCountVector (p : I → Ioi (0:ℝ))
    {J : Type*} {B : J → Set ℂ} (hB : ∀ i,MeasurableSet (B i)) :
    (Measure.pi (fun _ : I ↦ PlanarPoissonSample.law)).map
      (familyWindowCountVector B ∘ proportionalPartitionPoissonSample p)=
      (proportionalRingOpenPartitionPoissonLaw p : Measure (Option (Option I) → PlanarVagueMeasure)).map
        (familyWindowCountVector B) := by
  rw [← Measure.map_map (measurable_familyWindowCountVector B hB)
    (measurable_proportionalPartitionPoissonSample p),map_proportionalPartitionPoissonSample]

end NHBandPoisson
