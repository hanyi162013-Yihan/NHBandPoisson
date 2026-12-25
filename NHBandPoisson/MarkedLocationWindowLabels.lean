module

public import NHBandPoisson.MarkedRectangleLocationRestriction

/-! The marked counting measures in spectral windows enumerate
actual matrix eigenlines and active labels of the annular Poisson model. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical

namespace NHBandPoisson

def SpectralWindowLabels {I : Type*} (p : I→ℂ×ℝ) (B : Set ℂ) :=
  {i : I // (p i).1∈B}

instance {I : Type*} [Fintype I] (p : I→ℂ×ℝ) (B : Set ℂ) :
    Fintype (SpectralWindowLabels p B) := inferInstanceAs (Fintype {i : I // (p i).1∈B})

def spectralWindowPoint {I : Type*} {p : I→ℂ×ℝ} {B : Set ℂ} (i : SpectralWindowLabels p B) : ℂ×ℝ :=
  p i.val

theorem card_spectralWindowLabels_in_cell {I : Type*} [Fintype I] (p : I→ℂ×ℝ)
    {B C : Set ℂ} (hC : C⊆B) (T : Set ℝ) :
    Fintype.card {i : SpectralWindowLabels p B // spectralWindowPoint i∈C×ˢT}=
      Fintype.card {i : I // p i∈C×ˢT} := by
  exact Fintype.card_congr
    ⟨fun i ↦ ⟨i.val.val,i.property⟩,fun i ↦ ⟨⟨i.val,hC i.property.1⟩,i.property⟩,
      fun i ↦ by cases i; rfl,fun i ↦ by cases i; rfl⟩

private theorem markedVagueCount_eq_card_of_sum_dirac {I : Type*} [Fintype I]
    (X : MarkedVagueSpectrum) (p : I→ℂ×ℝ) (b : Bool) {C : Set ℂ} (hC : MeasurableSet C)
    {T : Set ℝ} (hT : MeasurableSet T)
    (hMeasure : X.measure (orientedSpectralWindow b C T)=∑ i,Measure.dirac (p i) (C×ˢT)) :
    markedVagueCount (orientedSpectralWindow b C T) X=Fintype.card {i : I // p i∈C×ˢT} := by
  let n := Fintype.card {i : I // p i∈C×ˢT}
  have he : X.measure (orientedSpectralWindow b C T)=(n:ℝ≥0∞) := by
    rw [hMeasure]
    unfold n
    rw [Fintype.card_subtype,Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : p i∈C×ˢT
    · rw [Measure.dirac_apply' _ (hC.prod hT),indicator_of_mem hi,ite_eq_left hi,Pi.one_apply,Nat.cast_one]
    · rw [Measure.dirac_apply' _ (hC.prod hT),indicator_of_notMem hi,ite_eq_right hi,Nat.cast_zero]
  rw [markedVagueCount,measureReal_def,he,ENNReal.toReal_natCast,Nat.floor_natCast]

def periodicLocationPoints {W L : ℕ} (maximizer b : Bool) (s : ℝ) (z : ℂ) (a : BandMatrix W L)
    (j : Fin (Fintype.card (Site W L))) : ℂ×ℝ :=
  (if maximizer then periodicMaximizerAtoms s z a (b,j) else periodicBarycenterAtoms s z a (b,j)).2

theorem periodicLocationPoints_mem_unitInterval {W L : ℕ} (maximizer b : Bool) (s : ℝ) (z : ℂ)
    (a : BandMatrix W L) (j : Fin (Fintype.card (Site W L))) :
    (periodicLocationPoints maximizer b s z a j).2∈Icc (0:ℝ) 1 := by
  cases maximizer
  · exact periodicBarycenterAtoms_mark_mem_unitInterval s z a (b,j)
  · exact periodicMaximizerAtoms_mark_mem_unitInterval s z a (b,j)

theorem markedVagueCount_periodicLocationWindow_eq_card {W L : ℕ}
    (maximizer b : Bool) (s : ℝ) (z : ℂ) (a : BandMatrix W L) {B C : Set ℂ}
    (hC : MeasurableSet C) (hSub : C⊆B) {T : Set ℝ} (hT : MeasurableSet T) :
    markedVagueCount (orientedSpectralWindow b C T) (periodicLocationObservation maximizer s z a)=
      Fintype.card {i : SpectralWindowLabels (periodicLocationPoints maximizer b s z a) B //
        spectralWindowPoint i∈C×ˢT} := by
  rw [card_spectralWindowLabels_in_cell _ hSub T]
  apply markedVagueCount_eq_card_of_sum_dirac _ _ b hC hT
  have he : periodicLocationObservation maximizer s z a=wholeOrientedObservation
      (fun i : Bool×Fin (Fintype.card (Site W L)) ↦ (i.1,periodicLocationPoints maximizer i.1 s z a i.2)) := by
    have hAtoms : (if maximizer then periodicMaximizerAtoms s z a else periodicBarycenterAtoms s z a)=
        (fun i : Bool×Fin (Fintype.card (Site W L)) ↦ (i.1,periodicLocationPoints maximizer i.1 s z a i.2)) := by
      funext i
      rcases i with ⟨tag,j⟩
      cases maximizer <;> cases tag <;> rfl
    cases maximizer
    · change wholeOrientedObservation (periodicBarycenterAtoms s z a)=_
      exact congrArg wholeOrientedObservation hAtoms
    · change wholeOrientedObservation (periodicMaximizerAtoms s z a)=_
      exact congrArg wholeOrientedObservation hAtoms
  rw [he]
  exact FiniteBorelObservation.ofAtoms_apply_orientedSpectralWindow
    (periodicLocationPoints maximizer · s z a) b hC hT

namespace MarkedPoissonSample

def annularLocationPoints (k : ℕ) (x : State) (i : Σ m : Fin k,Fin (x m.val).1) : ℂ×ℝ :=
  (((x i.1.val).2 i.2.val).1.val,((x i.1.val).2 i.2.val).2)

theorem markedVagueCount_poissonLocationWindow_eq_card (k : ℕ) (x : State)
    {B C : Set ℂ} (hC : MeasurableSet C) (hSub : C⊆B) (hBall : B⊆ball (0:ℂ) k)
    (b : Bool) {T : Set ℝ} (hT : MeasurableSet T) :
    markedVagueCount (orientedSpectralWindow b C T) (configuration x)=
      Fintype.card {i : SpectralWindowLabels (annularLocationPoints k x) B // spectralWindowPoint i∈C×ˢT} := by
  rw [card_spectralWindowLabels_in_cell _ hSub T]
  apply markedVagueCount_eq_card_of_sum_dirac _ _ b hC hT
  let D := orientedSpectralWindow b C T
  have hKD : D⊆spectralBall k := fun _ h ↦ hBall (hSub h.2.1)
  change (atoms x) D=_
  rw [atoms_apply_eq_finsetSum_of_subset_spectralBall x k (measurableSet_orientedSpectralWindow b hC hT) hKD,
    Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ (MarkedPoissonAnnulus.configuration m (x m)).measure D)]
  apply Finset.sum_congr rfl
  intro m _
  exact FiniteBorelObservation.ofAtoms_apply_orientedSpectralWindow
    (fun (_ : Bool) (j : Fin (x m.val).1) ↦ (((x m.val).2 j.val).1.val,((x m.val).2 j.val).2)) b hC hT

end MarkedPoissonSample

end NHBandPoisson
