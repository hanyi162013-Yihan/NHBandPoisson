module

public import NHBandPoisson.PhysicalLeafWindowStates
public import NHBandPoisson.ProportionalPartitionBorelWindowCoupling
public import NHBandPoisson.CoupledTestIntegral

/-! Joint bounded-window observations of both spectra and physical
eigenline positions, together with their cut-path reference views. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology Matrix

namespace NHBandPoisson

open FinitePlanarPoisson

abbrev PhysicalLeafView (I : Type*) := Sum (Option (Option I)) (Bool×I)

def appendLeafCopies {I X : Type*} (q : Option (Option I)→X) : PhysicalLeafView I→X
  | .inl c => q c
  | .inr (_,i) => q (some (some i))

theorem continuous_appendLeafCopies {I X : Type*} [TopologicalSpace X] :
    Continuous (appendLeafCopies (I:=I) (X:=X)) := by
  apply continuous_pi
  intro c
  cases c with
  | inl c => exact continuous_apply c
  | inr p => exact continuous_apply (some (some p.2))

variable {W L : ℕ} {I : Type*} [Fintype I]

def ringOpenLeafWindowStates (P : OpenPathPartition L) (e : I≃P.Leaf)
    (s : ℝ) (z : ℂ) (B : Set ℂ) (A : BandMatrix W L) (c : Option (Option I)) : State :=
  windowState B (ringOpenPartitionViewEigenvalues P e s z A c)

theorem measurable_ringOpenLeafWindowStates (P : OpenPathPartition L) (e : I≃P.Leaf)
    (s : ℝ) (z : ℂ) {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (ringOpenLeafWindowStates (W:=W) P e s z B) :=
  Measurable.of_eval fun c ↦ (measurable_windowState hB).comp
    (measurable_ringOpenPartitionViewEigenvalues P e s z c)

theorem configuration_ringOpenLeafWindowStates (P : OpenPathPartition L) (e : I≃P.Leaf)
    (s : ℝ) (z : ℂ) {B : Set ℂ} (hB : MeasurableSet B) (A : BandMatrix W L) :
    (fun c ↦ configuration (ringOpenLeafWindowStates P e s z B A c))=
      restrictSpectralViews B (ringOpenPartitionConfiguration P e s z A) := by
  funext c
  apply PlanarVagueMeasure.ext_measure
  unfold ringOpenLeafWindowStates
  rw [measure_configuration_windowState_eq_restrict B hB,ofFinite_ringOpenPartitionViewEigenvalues]
  rfl

def physicalLeafWindowStates (P : OpenPathPartition L) (e : I≃P.Leaf)
    (s : ℝ) (z a : ℂ) (B : Set ℂ) (ε : ℝ) (A : BandMatrix W L) : PhysicalLeafView I→State
  | .inl c => ringOpenLeafWindowStates P e s z B A c
  | .inr (false,i) => physicalRightLeafWindowState P (e i) s z a B ε A
  | .inr (true,i) => physicalLeftLeafWindowState P (e i) s z a B ε A

theorem measurable_physicalLeafWindowStates (P : OpenPathPartition L) (e : I≃P.Leaf)
    (s : ℝ) (z a : ℂ) {B : Set ℂ} (hB : MeasurableSet B) (ε : ℝ) :
    Measurable (physicalLeafWindowStates (W:=W) P e s z a B ε) := by
  apply Measurable.of_eval
  intro c
  rcases c with c | ⟨_ | _,i⟩
  · exact (measurable_pi_apply c).comp (measurable_ringOpenLeafWindowStates P e s z hB)
  · exact measurable_physicalRightLeafWindowState P (e i) s z a hB ε
  · exact measurable_physicalLeftLeafWindowState P (e i) s z a hB ε

omit [Fintype I] in
theorem physicalLeafWindowStates_activeMarks_mem (P : OpenPathPartition L) (e : I≃P.Leaf)
    (s : ℝ) (z a : ℂ) {B : Set ℂ} (hB : MeasurableSet B) (ε : ℝ) (A : BandMatrix W L)
    (c : PhysicalLeafView I) (j : ℕ) (hj : j∈Finset.range (physicalLeafWindowStates P e s z a B ε A c).1) :
    (physicalLeafWindowStates P e s z a B ε A c).2 j∈B := by
  rcases c with c | ⟨_ | _,i⟩ <;> exact windowState_activeMarks_mem hB _ j hj

theorem matchesWithin_physicalLeafWindowStates_appendLeafCopies
    (P : OpenPathPartition L) (e : I≃P.Leaf) (s : ℝ) (z : ℂ)
    {a : ℂ} {B : Set ℂ} (hB : MeasurableSet B) (ha : a∉B)
    {ε r : ℝ} (hε : ε<1/2) (hr : 0≤r) (A : BandMatrix W L)
    (hSep : A.charpoly.Separable) (hSep' : Aᴴ.charpoly.Separable)
    (hMatch : HasPhysicalLeafMatching P s z B ε r A) :
    ∀ c,MatchesWithin r (physicalLeafWindowStates P e s z a B ε A c)
      (appendLeafCopies (ringOpenLeafWindowStates P e s z B A) c) := by
  have hRight (i : I) :
      MatchesWithin r (physicalRightLeafWindowState P (e i) s z a B ε A)
        (ringOpenLeafWindowStates P e s z B A (some (some i))) := by
    have h := matchesWithin_physicalRightLeafWindowState_maskedCut P (e i) s z ha hε A hSep hMatch
    have hConfig := configuration_maskedCut_eq_leafWindowState P (e i) s z hB ha A
    have hZero := matchesWithin_zero_of_configuration_eq hConfig
    change MatchesWithin r (physicalRightLeafWindowState P (e i) s z a B ε A)
      (windowState B (fun j ↦ (s:ℂ)*(orderedEigenvalues (P.leafMatrix (cutPeriodicWrap A) (e i)) j-z)))
    simpa only [add_zero] using h.trans hZero
  intro c
  rcases c with c | ⟨_ | _,i⟩
  · change MatchesWithin r (ringOpenLeafWindowStates P e s z B A c) (ringOpenLeafWindowStates P e s z B A c)
    exact ⟨Equiv.refl _,by simp [hr]⟩
  · exact hRight i
  · have hConfig := configuration_physicalLeftLeafWindowState_eq_right P (e i) s z hB ha hε A hSep hSep' hMatch
    change MatchesWithin r (physicalLeftLeafWindowState P (e i) s z a B ε A)
      (ringOpenLeafWindowStates P e s z B A (some (some i)))
    simpa only [zero_add] using (matchesWithin_zero_of_configuration_eq hConfig).trans (hRight i)

end NHBandPoisson
