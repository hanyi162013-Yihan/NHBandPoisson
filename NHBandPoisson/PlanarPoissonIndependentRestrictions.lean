module

public import NHBandPoisson.PlanarVagueBorelMass
public import NHBandPoisson.UnitPoissonWindowRestriction
public import NHBandPoisson.FinitePlanarPoissonSuperposition
public import NHBandPoisson.FinitePoissonStateCount

/-! Restrictions of the same planar Poisson sample to disjoint
Borel windows are independent as random counting measures. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem PlanarVagueMeasure.measurable_measure : Measurable PlanarVagueMeasure.measure :=
  Measure.measurable_of_measurable_coe _ fun _ hB ↦ measurable_borelMass hB

theorem PlanarVagueMeasure.measurable_measure_restrict {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (fun p : PlanarVagueMeasure ↦ p.measure.restrict B) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp_rw [Measure.restrict_apply hS]
  exact measurable_borelMass (hS.inter hB)

namespace PlanarPoissonSample

open FinitePlanarPoisson (stateLaw windowLaw boundedWindow_volume_lt_top)

noncomputable def restrictedMeasureLaw (B : Set ℂ) (hBb : Bornology.IsBounded B) : Measure (Measure ℂ) :=
  (windowLaw B hBb : Measure PlanarVagueMeasure).map PlanarVagueMeasure.measure

theorem map_law_restrictedMeasure {B : Set ℂ} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) :
    law.map (fun x ↦ (atoms x).restrict B) = restrictedMeasureLaw B hBb := by
  change law.map (PlanarVagueMeasure.measure ∘ restrictedConfiguration B) = _
  rw [← Measure.map_map PlanarVagueMeasure.measurable_measure (measurable_restrictedConfiguration hB hBb),
    map_law_restrictedConfiguration hB hBb]
  rfl

private theorem measure_configuration_eq_zero_of_avoids (p : FinitePlanarPoisson.State)
    {B : Set ℂ} (hB : MeasurableSet B) (h : ∀ j∈Finset.range p.1,p.2 j∉B) :
    (FinitePlanarPoisson.configuration p).measure B=0 := by
  rw [FinitePlanarPoisson.measure_configuration,Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Measure.dirac_apply' _ hB,Set.indicator_of_notMem (h j hj)]

set_option maxHeartbeats 2200000 in
/-- The joint law of the restrictions is the product of their
Poisson laws. Intersections of area zero are allowed. -/
theorem map_law_restrictedMeasures_eq_pi_of_areaDisjoint {I : Type*} [Fintype I]
    (B : I → Set ℂ) (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i))
    (hDis : ∀ i j, i≠j → volume (B i∩B j)=0) :
    law.map (fun x i ↦ (atoms x).restrict (B i)) = Measure.pi (fun i ↦ restrictedMeasureLaw (B i) (hBb i)) := by
  classical
  let U := ⋃ i,B i
  let σ (i : I) := (volume : Measure ℂ).restrict (B i)
  have hU : MeasurableSet U := MeasurableSet.iUnion hB
  have hUb : Bornology.IsBounded U := Bornology.isBounded_iUnion.mpr hBb
  have : ∀ i, IsFiniteMeasure (σ i) := fun i ↦ ⟨by
    change (volume.restrict (B i)) univ < ∞
    rw [Measure.restrict_apply_univ]
    exact boundedWindow_volume_lt_top (hBb i)⟩
  have hσ : (volume : Measure ℂ).restrict U = ∑ i,σ i := by
    rw [show U = ⋃ i,B i from rfl,
      Measure.restrict_iUnion_ae (fun i j hij ↦ hDis i j hij) (fun i ↦ (hB i).nullMeasurableSet),
      Measure.sum_fintype]
  let F (p : I→FinitePlanarPoisson.State) := PlanarVagueMeasure.finiteSum
    (fun i ↦ FinitePlanarPoisson.configuration (p i))
  let G (p : PlanarVagueMeasure) (i : I) := p.measure.restrict (B i)
  let ν := Measure.pi fun i ↦ stateLaw (σ i)
  have hF : Measurable F := (PlanarVagueMeasure.continuous_finiteSum.comp
    (continuous_pi fun i ↦ FinitePlanarPoisson.continuous_configuration.comp (continuous_apply i))).measurable
  have hG : Measurable G := Measurable.of_eval fun i ↦ PlanarVagueMeasure.measurable_measure_restrict (hB i)
  have hEq : (fun x i ↦ (atoms x).restrict (B i)) = G ∘ restrictedConfiguration U := by
    funext x i
    change (atoms x).restrict (B i) = ((atoms x).restrict U).restrict (B i)
    rw [Measure.restrict_restrict (hB i),inter_eq_left.mpr (subset_iUnion B i)]
  rw [hEq,← Measure.map_map hG (measurable_restrictedConfiguration hU hUb),
    map_law_restrictedConfiguration hU hUb]
  have hWin : (windowLaw U hUb : Measure PlanarVagueMeasure) = ν.map F := by
    change (stateLaw (volume.restrict U)).map FinitePlanarPoisson.configuration = _
    rw [hσ]
    exact FinitePlanarPoisson.law_finsetSum_eq_map_state_finiteSum σ
  rw [hWin,Measure.map_map hG hF]
  have hSupport (j : I) : ∀ᵐ p ∂ν, (FinitePlanarPoisson.configuration (p j)).measure (B j)ᶜ=0 := by
    have h₀ : σ j (B j)ᶜ = 0 := by
      change (volume.restrict (B j)) (B j)ᶜ = 0
      rw [Measure.restrict_apply (hB j).compl,compl_inter_self,measure_empty]
    have hMP : MeasurePreserving (Function.eval j) ν (stateLaw (σ j)) := measurePreserving_eval _ j
    exact (hMP.quasiMeasurePreserving.ae (FinitePlanarPoisson.ae_stateLaw_activeMarks_mem _ h₀)).mono
      (fun p hp ↦ measure_configuration_eq_zero_of_avoids (p j) (hB j).compl
        (fun k hk hK ↦ hK (hp k hk)))
  have hZero (i j : I) (hij : i≠j) :
      ∀ᵐ p ∂ν, (FinitePlanarPoisson.configuration (p j)).measure (B i)=0 := by
    have h₀ : σ j (B i) = 0 := by
      change (volume.restrict (B j)) (B i) = 0
      rw [Measure.restrict_apply (hB i),hDis i j hij]
    have hMP : MeasurePreserving (Function.eval j) ν (stateLaw (σ j)) := measurePreserving_eval _ j
    have h₁ : σ j (B i)ᶜᶜ=0 := by simpa only [compl_compl] using h₀
    exact (hMP.quasiMeasurePreserving.ae (FinitePlanarPoisson.ae_stateLaw_activeMarks_mem _ h₁)).mono
      (fun p hp ↦ measure_configuration_eq_zero_of_avoids (p j) (hB i) hp)
  have hS : ∀ᵐ p ∂ν,∀ j, (FinitePlanarPoisson.configuration (p j)).measure (B j)ᶜ=0 :=
    ae_all_iff.mpr hSupport
  have hZ : ∀ᵐ p ∂ν,∀ i j, i≠j → (FinitePlanarPoisson.configuration (p j)).measure (B i)=0 := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases h : i=j
    · exact ae_of_all _ fun _ hne ↦ (hne h).elim
    · exact (hZero i j h).mono fun _ hp _ ↦ hp
  have hAlmost : G ∘ F =ᵐ[ν] fun p i ↦ (FinitePlanarPoisson.configuration (p i)).measure := by
    filter_upwards [hS,hZ] with p hp hq
    funext i
    change (∑ j,(FinitePlanarPoisson.configuration (p j)).measure).restrict (B i) =
      (FinitePlanarPoisson.configuration (p i)).measure
    rw [← Measure.sum_fintype,Measure.restrict_sum_of_countable,Measure.sum_fintype,Finset.sum_eq_single i]
    · apply Measure.restrict_eq_self_of_ae_mem
      simpa only [mem_compl_iff,not_not] using (measure_eq_zero_iff_ae_notMem.mp (hp i))
    · intro j _ hji
      exact Measure.restrict_eq_zero.mpr (hq i j hji.symm)
    · simp
  rw [Measure.map_congr hAlmost]
  let f (i : I) (p : FinitePlanarPoisson.State) := (FinitePlanarPoisson.configuration p).measure
  have hf (i : I) : Measurable (f i) :=
    PlanarVagueMeasure.measurable_measure.comp FinitePlanarPoisson.continuous_configuration.measurable
  have : ∀ i, IsProbabilityMeasure ((stateLaw (σ i)).map (f i)) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).mpr inferInstance
  rw [Measure.pi_map_pi (fun i ↦ (hf i).aemeasurable)]
  congr 1
  funext i
  change (stateLaw (σ i)).map (f i) = restrictedMeasureLaw (B i) (hBb i)
  rw [restrictedMeasureLaw,show (windowLaw (B i) (hBb i) : Measure PlanarVagueMeasure) =
    (stateLaw (σ i)).map FinitePlanarPoisson.configuration from rfl,
    Measure.map_map PlanarVagueMeasure.measurable_measure FinitePlanarPoisson.continuous_configuration.measurable]
  rfl

end PlanarPoissonSample

end NHBandPoisson
