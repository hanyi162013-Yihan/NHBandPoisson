module

public import NHBandPoisson.OrientedSpectralWindow
public import NHBandPoisson.PlanarPoissonBorelWindowCounts
public import NHBandPoisson.PhysicalMaximizerFiniteObservation

/-! The right-oriented marks retain each actual spectral point
exactly once, so their window count recovers the unmarked count. -/

@[expose] public section

noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Matrix ComplexConjugate

namespace NHBandPoisson

theorem real_wholePeriodicBarycenter_orientedSpectralWindow
    {W L : ℕ} (s : ℝ) (z : ℂ) (A : BandMatrix W L)
    {B : Set ℂ} (hB : MeasurableSet B) {T : Set ℝ} (hT : MeasurableSet T) (hIn : Icc (0:ℝ) 1⊆T) :
    (wholePeriodicBarycenterObservation s z A).measure.real (orientedSpectralWindow false B T)=
      (scaledBandWindowCount s z B A:ℝ) := by
  let x (b : Bool) (j : Fin (Fintype.card (Site W L))) := (periodicBarycenterAtoms s z A (b,j)).2
  have hx : (fun i : Bool×Fin (Fintype.card (Site W L)) ↦ (i.1,x i.1 i.2))=
      periodicBarycenterAtoms s z A := by
    funext i
    rcases i with ⟨b,j⟩
    cases b <;> rfl
  change (((FiniteBorelObservation.ofAtoms Finset.univ (periodicBarycenterAtoms s z A)).finiteMeasure:
    Measure OrientedBarycenterPoint) (orientedSpectralWindow false B T)).toReal=_
  rw [← hx,FiniteBorelObservation.ofAtoms_apply_orientedSpectralWindow x false hB hT,scaledBandWindowCount_cast_eq_sum]
  have hEq (i : Fin (Fintype.card (Site W L))) :
      Measure.dirac (x false i) (B×ˢT)=B.indicator (1:ℂ→ℝ≥0∞) ((s:ℂ)*(orderedEigenvalues A i-z)) := by
    rw [Measure.dirac_apply' _ (hB.prod hT)]
    have hLocation : (x false i).2∈T := hIn (periodicBarycenterAtoms_mark_mem_unitInterval s z A (false,i))
    have hSpectral : (x false i).1=(s:ℂ)*(orderedEigenvalues A i-z) := rfl
    rw [← hSpectral]
    by_cases h : (x false i).1∈B
    · have hp : x false i∈B×ˢT := ⟨h,hLocation⟩
      rw [indicator_of_mem hp,indicator_of_mem h]
      rfl
    · have hp : x false i∉B×ˢT := fun hp ↦ h hp.1
      rw [indicator_of_notMem hp,indicator_of_notMem h]
  have hFin (i : Fin (Fintype.card (Site W L))) : Measure.dirac (x false i) (B×ˢT)≠∞ :=
    measure_ne_top _ _
  rw [ENNReal.toReal_sum (fun i _ ↦ hFin i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [hEq]
  by_cases hi : (s:ℂ)*(orderedEigenvalues A i-z)∈B <;> simp [hi]

namespace MarkedPoissonSample

/-- The actual finite point count of the planar projection. -/
def spectralWindowCount (B : Set ℂ) (x : State) : ℕ :=
  ⌊(PlanarPoissonSample.atoms (forgetLocations x) B).toReal⌋₊

theorem measurable_spectralWindowCount {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (spectralWindowCount B) :=
  ((PlanarPoissonSample.measurable_atoms_apply hB).comp measurable_forgetLocations).ennreal_toReal.nat_floor

theorem real_spectralWindowCountEvent {B : Set ℂ} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) (m : ℕ) :
    law.real {x | spectralWindowCount B x=m}=(poissonMeasure (volume B).toNNReal).real {m} := by
  let D (_ : Unit) := B
  let P (x : PlanarPoissonSample.State) (_ : Unit) := ⌊(PlanarPoissonSample.atoms x B).toReal⌋₊
  let k (_ : Unit) := m
  have hP : Measurable P := PlanarPoissonSample.measurable_borelWindowCountVector (B:=D) (fun _ ↦ hB)
  have hE : {x | spectralWindowCount B x=m}=forgetLocations ⁻¹' (P ⁻¹' {k}) := by
    ext x
    change spectralWindowCount B x=m ↔ P (forgetLocations x)=k
    exact ⟨fun h ↦ funext (fun _ ↦ h),fun h ↦ congrFun h ()⟩
  rw [measureReal_def,measureReal_def,hE,← Measure.map_apply measurable_forgetLocations (hP (measurableSet_singleton _)),
    map_law_forgetLocations,← Measure.map_apply hP (measurableSet_singleton _)]
  change (PlanarPoissonSample.borelWindowCountVectorLaw D {k}).toReal=
    (poissonMeasure (volume B).toNNReal {m}).toReal
  rw [PlanarPoissonSample.borelWindowCountVectorLaw_singleton_eq_product
    (fun _ ↦ hB) (fun _ ↦ hBb) (fun i j h ↦ (h (Subsingleton.elim i j)).elim) k]
  simp [D,k]

theorem ae_real_orientedSpectralWindow_eq_count (b : Bool) {B : Set ℂ} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) {T : Set ℝ} (hT : MeasurableSet T) (hIn : Icc (0:ℝ) 1⊆T) :
    ∀ᵐ x ∂law,(configuration x).measure.real (orientedSpectralWindow b B T)=(spectralWindowCount B x:ℝ) := by
  filter_upwards [ae_marks_mem_unitInterval] with x hx
  rw [measureReal_def,measure_orientedSpectralWindow x b hB hT (fun m j ↦ hIn (hx m j))]
  obtain ⟨n,hn⟩ := PlanarPoissonSample.exists_nat_atoms_apply_of_bounded (forgetLocations x) hB hBb
  simp only [spectralWindowCount,hn,ENNReal.toReal_natCast,Nat.floor_natCast]

end MarkedPoissonSample

end NHBandPoisson
