module

public import NHBandPoisson.MarkedPoissonSpectralProjection
public import NHBandPoisson.MarkedPoissonWindowLaw
public import NHBandPoisson.LocallyFiniteVagueBorelMass
public import NHBandPoisson.PlanarPoissonWindowCounts
public import NHBandPoisson.BarycenterObservationRectangles

/-! The oriented counting measures read the planar spectral counts
whenever the location window contains the block locations. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

abbrev orientedSpectralWindow := barycenterRectangle

theorem measurableSet_orientedSpectralWindow (b : Bool) {B : Set ℂ} (hB : MeasurableSet B)
    {T : Set ℝ} (hT : MeasurableSet T) : MeasurableSet (orientedSpectralWindow b B T) :=
  measurableSet_barycenterRectangle b hB hT

theorem isCompact_closure_orientedSpectralWindow (b : Bool) {B : Set ℂ}
    (hB : Bornology.IsBounded B) {T : Set ℝ} (hT : Bornology.IsBounded T) :
    IsCompact (closure (orientedSpectralWindow b B T)) := by
  rw [orientedSpectralWindow,barycenterRectangle,closure_prod_eq,closure_prod_eq,closure_singleton]
  exact isCompact_singleton.prod (hB.isCompact_closure.prod hT.isCompact_closure)

theorem frontier_orientedSpectralWindow (b : Bool) (B : Set ℂ) (T : Set ℝ) :
    frontier (orientedSpectralWindow b B T)=
      orientedSpectralWindow b (closure B) (frontier T) ∪
      orientedSpectralWindow b (frontier B) (closure T) := by
  have hSingleton : frontier ({b} : Set Bool)=∅ :=
    (isClopen_discrete _).frontier_eq
  simp only [orientedSpectralWindow,barycenterRectangle,frontier_prod_eq,closure_singleton,hSingleton,
    empty_prod,union_empty,prod_union]

namespace FiniteBorelObservation

theorem ofAtoms_apply_orientedSpectralWindow {I : Type*} [Fintype I]
    (x : Bool→I→ℂ×ℝ) (b : Bool) {B : Set ℂ} (hB : MeasurableSet B)
    {T : Set ℝ} (hT : MeasurableSet T) :
    ((ofAtoms Finset.univ (fun i : Bool×I ↦ (i.1,x i.1 i.2))).finiteMeasure:Measure OrientedBarycenterPoint)
      (orientedSpectralWindow b B T)=∑ i,(Measure.dirac (x b i)) (B×ˢT) := by
  let D := orientedSpectralWindow b B T
  have hD : MeasurableSet D := measurableSet_orientedSpectralWindow b hB hT
  change (∑ i : Bool×I,Measure.dirac (i.1,x i.1 i.2)) D=_
  rw [Measure.finsetSum_apply,Fintype.sum_prod_type,Finset.sum_eq_single b]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Measure.dirac_apply' _ hD,Measure.dirac_apply' _ (hB.prod hT)]
    by_cases hi : x b i∈B×ˢT
    · have hx : (b,x b i)∈D := ⟨mem_singleton b,hi⟩
      rw [indicator_of_mem hx,indicator_of_mem hi]
      rfl
    · have hx : (b,x b i)∉D := fun h ↦ hi h.2
      rw [indicator_of_notMem hx,indicator_of_notMem hi]
  · intro c _ hcb
    apply Finset.sum_eq_zero
    intro i _
    have hx : (c,x c i)∉D := fun h ↦ hcb h.1
    rw [Measure.dirac_apply' _ hD,indicator_of_notMem hx]
  · simp

end FiniteBorelObservation

namespace MarkedPoissonAnnulus

theorem measure_orientedSpectralWindow {m : ℕ} (p : State m) (b : Bool)
    {B : Set ℂ} (hB : MeasurableSet B) {T : Set ℝ} (hT : MeasurableSet T)
    (hMarks : ∀ j,(p.2 j).2∈T) :
    (configuration m p).measure (orientedSpectralWindow b B T)=
      PlanarPoissonWindow.atoms (forgetLocation p) B := by
  rw [show (configuration m p).measure=
    ((FiniteBorelObservation.ofAtoms Finset.univ
      (fun i : Bool×Fin p.1 ↦ (i.1,((p.2 i.2.val).1.val,(p.2 i.2.val).2)))).finiteMeasure:
      Measure OrientedBarycenterPoint) from rfl,
    FiniteBorelObservation.ofAtoms_apply_orientedSpectralWindow
      (fun (_ : Bool) (i : Fin p.1) ↦ ((p.2 i.val).1.val,(p.2 i.val).2)) b hB hT,
    PlanarPoissonWindow.atoms,Measure.finsetSum_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (Measure.dirac ((p.2 j).1.val,(p.2 j).2)) (B×ˢT))]
  apply Finset.sum_congr rfl
  intro j _
  unfold forgetLocation
  rw [Measure.dirac_apply' _ (hB.prod hT),Measure.dirac_apply' _ hB]
  by_cases hj : (p.2 j).1.val∈B
  · have hp : ((p.2 j).1.val,(p.2 j).2)∈B×ˢT := ⟨hj,hMarks j⟩
    rw [indicator_of_mem hp,indicator_of_mem hj]
    rfl
  · have hp : ((p.2 j).1.val,(p.2 j).2)∉B×ˢT := fun h ↦ hj h.1
    rw [indicator_of_notMem hp,indicator_of_notMem hj]

theorem measure_orientedSpectralWindow_eq_zero_of_marks_avoid {m : ℕ} (p : State m) (b : Bool)
    {B : Set ℂ} (hB : MeasurableSet B) {T : Set ℝ} (hT : MeasurableSet T)
    (hMarks : ∀ j,(p.2 j).2∉T) :
    (configuration m p).measure (orientedSpectralWindow b B T)=0 := by
  rw [show (configuration m p).measure=
    ((FiniteBorelObservation.ofAtoms Finset.univ
      (fun i : Bool×Fin p.1 ↦ (i.1,((p.2 i.2.val).1.val,(p.2 i.2.val).2)))).finiteMeasure:
      Measure OrientedBarycenterPoint) from rfl,
    FiniteBorelObservation.ofAtoms_apply_orientedSpectralWindow
      (fun (_ : Bool) (i : Fin p.1) ↦ ((p.2 i.val).1.val,(p.2 i.val).2)) b hB hT]
  apply Finset.sum_eq_zero
  intro j _
  have h : ((p.2 j.val).1.val,(p.2 j.val).2)∉B×ˢT := fun h ↦ hMarks j.val h.2
  rw [Measure.dirac_apply' _ (hB.prod hT),indicator_of_notMem h]

end MarkedPoissonAnnulus

namespace MarkedPoissonSample

theorem measure_orientedSpectralWindow (x : State) (b : Bool) {B : Set ℂ} (hB : MeasurableSet B)
    {T : Set ℝ} (hT : MeasurableSet T) (hMarks : ∀ m j,((x m).2 j).2∈T) :
    (configuration x).measure (orientedSpectralWindow b B T)=
      PlanarPoissonSample.atoms (forgetLocations x) B := by
  change atoms x (orientedSpectralWindow b B T)=_
  rw [atoms,Measure.sum_apply _ (measurableSet_orientedSpectralWindow b hB hT),
    PlanarPoissonSample.atoms,Measure.sum_apply _ hB]
  apply tsum_congr
  intro m
  exact MarkedPoissonAnnulus.measure_orientedSpectralWindow (x m) b hB hT (hMarks m)

theorem ae_frontier_orientedSpectralWindow_null (b : Bool) {B : Set ℂ} (hB : volume (frontier B)=0)
    {T : Set ℝ} (hT : Icc (0:ℝ) 1⊆interior T) :
    ∀ᵐ x ∂law,(configuration x).measure (frontier (orientedSpectralWindow b B T))=0 := by
  have hSpec := PlanarPoissonSample.ae_atoms_null_of_volume_null isClosed_frontier.measurableSet hB
  have hLift := ae_of_ae_map measurable_forgetLocations.aemeasurable (map_law_forgetLocations.symm ▸ hSpec)
  filter_upwards [ae_marks_mem_unitInterval,hLift] with x hx hSpectral
  rw [frontier_orientedSpectralWindow]
  apply measure_union_null
  · change atoms x (orientedSpectralWindow b (closure B) (frontier T))=0
    rw [atoms,Measure.sum_apply _ (measurableSet_orientedSpectralWindow b isClosed_closure.measurableSet
      isClosed_frontier.measurableSet)]
    have hZero (m : ℕ) : (MarkedPoissonAnnulus.configuration m (x m)).measure
        (orientedSpectralWindow b (closure B) (frontier T))=0 :=
      MarkedPoissonAnnulus.measure_orientedSpectralWindow_eq_zero_of_marks_avoid
        (x m) b isClosed_closure.measurableSet isClosed_frontier.measurableSet
        (fun j h ↦ h.2 (hT (hx m j)))
    simp_rw [hZero,tsum_zero]
  · rw [measure_orientedSpectralWindow x b isClosed_frontier.measurableSet isClosed_closure.measurableSet
      (fun m j ↦ subset_closure (interior_subset (hT (hx m j))))]
    exact hSpectral

end MarkedPoissonSample

end NHBandPoisson
