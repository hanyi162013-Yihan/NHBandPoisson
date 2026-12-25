module

public import NHBandPoisson.PlanarPoissonIndependentRestrictions
public import NHBandPoisson.FinitePoissonWindowImages
public import NHBandPoisson.FinitePoissonStateMatching

/-! Independent restricted Poisson measures stay independent after
applying measurable location maps in their respective windows. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

namespace FinitePlanarPoisson

noncomputable def countingMeasureLaw (σ : Measure ℂ) : Measure (Measure ℂ) :=
  (stateLaw σ).map (PlanarVagueMeasure.measure ∘ configuration)

instance (σ : Measure ℂ) [IsFiniteMeasure σ] : IsProbabilityMeasure (countingMeasureLaw σ) :=
  (Measure.isProbabilityMeasure_map_iff
    (PlanarVagueMeasure.measurable_measure.comp continuous_configuration.measurable).aemeasurable).mpr inferInstance

theorem map_countingMeasureLaw (σ : Measure ℂ) [IsFiniteMeasure σ] {T : ℂ → ℂ} (hT : Measurable T) :
    (countingMeasureLaw σ).map (Measure.map T) = countingMeasureLaw (σ.map T) := by
  let B (_ : Unit) : Set ℂ := univ
  let G (_ : Unit) := T
  have hB (i : Unit) : MeasurableSet (B i) := MeasurableSet.univ
  have hG (i : Unit) : Measurable (G i) := hT
  have hDis : Pairwise fun i j ↦ Disjoint (B i) (B j) := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
  let F := windowImageConfiguration B G
  have hF : Measurable F := measurable_windowImageConfiguration hB hG
  have hLaw := congrArg (fun p : ProbabilityMeasure PlanarVagueMeasure ↦ (p : Measure PlanarVagueMeasure))
    (windowImageLaw_eq_poissonLaw_of_disjoint σ hB hG hDis)
  change (stateLaw σ).map F = (stateLaw (∑ i, (σ.restrict (B i)).map (G i))).map configuration at hLaw
  have he : (∑ i, (σ.restrict (B i)).map (G i)) = σ.map T := by
    simp [B,G]
  rw [he] at hLaw
  have hMap : Measure.map T ∘ (PlanarVagueMeasure.measure ∘ configuration) = PlanarVagueMeasure.measure ∘ F := by
    funext p
    change (configuration p).measure.map T = (F p).measure
    rw [measure_windowImageConfiguration hB hG]
    simp [B,G]
  unfold countingMeasureLaw
  rw [Measure.map_map (Measure.measurable_map T hT)
    (PlanarVagueMeasure.measurable_measure.comp continuous_configuration.measurable),hMap,
    ← Measure.map_map PlanarVagueMeasure.measurable_measure hF,hLaw,
    Measure.map_map PlanarVagueMeasure.measurable_measure continuous_configuration.measurable]

theorem MatchesWithin.mapLocations_of_isometry {p q : State} {r : ℝ} (h : MatchesWithin r p q)
    {T : ℂ → ℂ} (hT : Isometry T) :
    MatchesWithin r (mapLocations T p) (mapLocations T q) := by
  obtain ⟨e,he⟩ := h
  refine ⟨e,fun j ↦ ?_⟩
  change ‖T (p.2 j.val)-T (q.2 (e j).val)‖ ≤ r
  rw [← dist_eq_norm,hT.dist_eq,dist_eq_norm]
  exact he j

end FinitePlanarPoisson

namespace PlanarPoissonSample

/-- Independently push each restriction through its own location map.
The product intensities are the corresponding pushforwards of area. -/
theorem map_law_restrictedMeasureImages_eq_pi_of_areaDisjoint {I : Type*} [Fintype I]
    (B : I → Set ℂ) (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i))
    (hDis : ∀ i j, i≠j → volume (B i∩B j)=0) (T : I → ℂ → ℂ) (hT : ∀ i, Measurable (T i)) :
    law.map (fun x i ↦ ((atoms x).restrict (B i)).map (T i)) =
      Measure.pi (fun i ↦ FinitePlanarPoisson.countingMeasureLaw ((volume.restrict (B i)).map (T i))) := by
  let f (i : I) := Measure.map (T i)
  have hf (i : I) : Measurable (f i) := Measure.measurable_map _ (hT i)
  let g (q : State) (i : I) := (atoms q).restrict (B i)
  have hg (i : I) : Measurable (fun q ↦ g q i) := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp_rw [g,Measure.restrict_apply hS]
    exact measurable_atoms_apply (hS.inter (hB i))
  let G (p : I → Measure ℂ) (i : I) := f i (p i)
  have hG : Measurable G := Measurable.of_eval fun i ↦ (hf i).comp (measurable_pi_apply i)
  have hLaw (i : I) : restrictedMeasureLaw (B i) (hBb i) =
      FinitePlanarPoisson.countingMeasureLaw (volume.restrict (B i)) := by
    unfold restrictedMeasureLaw FinitePlanarPoisson.countingMeasureLaw
    rw [show (FinitePlanarPoisson.windowLaw (B i) (hBb i) : Measure PlanarVagueMeasure) =
      (FinitePlanarPoisson.stateLaw (volume.restrict (B i))).map FinitePlanarPoisson.configuration from rfl,
      Measure.map_map PlanarVagueMeasure.measurable_measure FinitePlanarPoisson.continuous_configuration.measurable]
  have : ∀ i, IsFiniteMeasure ((volume : Measure ℂ).restrict (B i)) := fun i ↦ ⟨by
    rw [Measure.restrict_apply_univ]
    exact FinitePlanarPoisson.boundedWindow_volume_lt_top (hBb i)⟩
  have : ∀ i, IsProbabilityMeasure ((restrictedMeasureLaw (B i) (hBb i)).map (f i)) := by
    intro i
    rw [hLaw i,FinitePlanarPoisson.map_countingMeasureLaw _ (hT i)]
    infer_instance
  change law.map (G ∘ g) = _
  rw [← Measure.map_map hG (Measurable.of_eval hg),
    map_law_restrictedMeasures_eq_pi_of_areaDisjoint B hB hBb hDis,
    Measure.pi_map_pi (fun i ↦ (hf i).aemeasurable)]
  congr 1
  funext i
  rw [hLaw i,FinitePlanarPoisson.map_countingMeasureLaw _ (hT i)]

end PlanarPoissonSample

end NHBandPoisson
