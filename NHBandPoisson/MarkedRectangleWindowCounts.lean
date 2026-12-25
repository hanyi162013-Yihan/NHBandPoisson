module

public import NHBandPoisson.OrientedSpectralWindow
public import NHBandPoisson.BarycenterRectangleCountComparison
public import NHBandPoisson.PhysicalMaximizerFiniteObservation

/-! Read counts in marked rectangles from the full configurations,
including the Poisson model's null boundary property. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

def markedVagueCount (D : Set OrientedBarycenterPoint) (p : MarkedVagueSpectrum) : ℕ :=
  ⌊p.measure.real D⌋₊

theorem measurable_markedVagueCount {D : Set OrientedBarycenterPoint} (hD : MeasurableSet D) :
    Measurable (markedVagueCount D) :=
  (LocallyFiniteBorelObservation.measurable_borelMass hD).ennreal_toReal.nat_floor

theorem markedVagueCount_wholeOrientedObservation {I : Type*} [Fintype I]
    (x : I→OrientedBarycenterPoint) {D : Set OrientedBarycenterPoint} (hD : MeasurableSet D) :
    markedVagueCount D (wholeOrientedObservation x)=FiniteBorelObservation.atomCount Finset.univ x D := by
  change ⌊((FiniteBorelObservation.ofAtoms Finset.univ x).finiteMeasure:Measure OrientedBarycenterPoint).real D⌋₊=_
  rw [FiniteBorelObservation.ofAtoms_measureReal_eq_atomCount _ _ hD,Nat.floor_natCast]

theorem real_wholeOrientedObservation_eq_markedVagueCount {I : Type*} [Fintype I]
    (x : I→OrientedBarycenterPoint) {D : Set OrientedBarycenterPoint} (hD : MeasurableSet D) :
    (wholeOrientedObservation x).measure.real D=(markedVagueCount D (wholeOrientedObservation x):ℝ) := by
  rw [markedVagueCount_wholeOrientedObservation x hD]
  exact FiniteBorelObservation.ofAtoms_measureReal_eq_atomCount _ _ hD

namespace MarkedPoissonAnnulus

open PlanarPoissonWindow (support positions rate)

theorem map_law_location (m j : ℕ) : (law m).map (fun p ↦ (p.2 j).2)=uniformBlockLocationLaw := by
  let ν := (positions m).prod uniformBlockLocationLaw
  let Q := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hQ : Q.map (fun q ↦ q j)=ν := Measure.infinitePi_map_eval _ j
  have hLaw : (law m).map Prod.snd=Q := by
    change ((ProbabilityTheory.poissonMeasure (rate m)).prod Q).map Prod.snd=Q
    simp [Measure.map_snd_prod]
  change (law m).map (Prod.snd ∘ (fun q ↦ q j) ∘ Prod.snd)=_
  rw [← Measure.map_map measurable_snd ((measurable_pi_apply j).comp measurable_snd),
    ← Measure.map_map (measurable_pi_apply j) measurable_snd,hLaw,hQ]
  simp [ν,Measure.map_snd_prod]

end MarkedPoissonAnnulus

namespace MarkedPoissonSample

theorem ae_locations_avoid_null {T : Set ℝ} (hT : uniformBlockLocationLaw T=0) :
    ∀ᵐ x ∂law,∀ m j,((x m).2 j).2∉T := by
  rw [ae_all_iff]
  intro m
  rw [ae_all_iff]
  intro j
  let F (p : MarkedPoissonAnnulus.State m) := (p.2 j).2
  have hF : Measurable F := measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)
  have hT₁ := measure_eq_zero_iff_ae_notMem.mp hT
  have hM : ∀ᵐ p ∂MarkedPoissonAnnulus.law m,F p∉T :=
    ae_of_ae_map hF.aemeasurable ((MarkedPoissonAnnulus.map_law_location m j).symm ▸ hT₁)
  exact ae_of_ae_map (measurable_pi_apply m).aemeasurable
    ((Measure.infinitePi_map_eval MarkedPoissonAnnulus.law m).symm ▸ hM)

theorem ae_frontier_markedRectangle_null (b : Bool) {B : Set ℂ} {T : Set ℝ}
    (hB : volume (frontier B)=0) (hT : uniformBlockLocationLaw (frontier T)=0) :
    ∀ᵐ x ∂law,(configuration x).measure (frontier (orientedSpectralWindow b B T))=0 := by
  have hSpec := PlanarPoissonSample.ae_atoms_null_of_volume_null isClosed_frontier.measurableSet hB
  have hLift := ae_of_ae_map measurable_forgetLocations.aemeasurable (map_law_forgetLocations.symm ▸ hSpec)
  filter_upwards [ae_locations_avoid_null hT,hLift] with x hx hSpectral
  rw [frontier_orientedSpectralWindow]
  apply measure_union_null
  · change atoms x (orientedSpectralWindow b (closure B) (frontier T))=0
    rw [atoms,Measure.sum_apply _ (measurableSet_orientedSpectralWindow b isClosed_closure.measurableSet
      isClosed_frontier.measurableSet)]
    have hZero (m : ℕ) : (MarkedPoissonAnnulus.configuration m (x m)).measure
        (orientedSpectralWindow b (closure B) (frontier T))=0 :=
      MarkedPoissonAnnulus.measure_orientedSpectralWindow_eq_zero_of_marks_avoid
        (x m) b isClosed_closure.measurableSet isClosed_frontier.measurableSet (hx m)
    simp_rw [hZero,tsum_zero]
  · apply measure_mono_null (show orientedSpectralWindow b (frontier B) (closure T)⊆
      orientedSpectralWindow b (frontier B) univ from fun q h ↦ ⟨h.1,h.2.1,mem_univ _⟩)
    rw [measure_orientedSpectralWindow x b isClosed_frontier.measurableSet MeasurableSet.univ
      (fun _ _ ↦ mem_univ _)]
    exact hSpectral

theorem exists_nat_atoms_apply_of_spectralBound (x : State) {D : Set OrientedBarycenterPoint}
    (hD : MeasurableSet D) {B : Set ℂ} (hBb : Bornology.IsBounded B) (hSub : ∀ q∈D,q.2.1∈B) :
    ∃ n : ℕ,(atoms x) D=(n:ℝ≥0∞) := by
  obtain ⟨k,hk⟩ := exists_nat_spectralWindow_bound hBb
  have hKD : D⊆spectralBall k := fun q hq ↦ hk (hSub q hq)
  let count (m : ℕ) := FiniteBorelObservation.atomCount Finset.univ (MarkedPoissonAnnulus.activeAtoms (x m)) D
  refine ⟨∑ m∈Finset.range k,count m,?_⟩
  rw [atoms_apply_eq_finsetSum_of_subset_spectralBall x k hD hKD,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro m _
  exact FiniteBorelObservation.ofAtoms_measure_eq_atomCount Finset.univ _ hD

theorem real_configuration_eq_markedVagueCount (x : State) {D : Set OrientedBarycenterPoint}
    (hD : MeasurableSet D) {B : Set ℂ} (hBb : Bornology.IsBounded B) (hSub : ∀ q∈D,q.2.1∈B) :
    (configuration x).measure.real D=(markedVagueCount D (configuration x):ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_atoms_apply_of_spectralBound x hD hBb hSub
  change ((atoms x) D).toReal=(⌊((atoms x) D).toReal⌋₊:ℝ)
  rw [hn,ENNReal.toReal_natCast,Nat.floor_natCast]

end MarkedPoissonSample

end NHBandPoisson
