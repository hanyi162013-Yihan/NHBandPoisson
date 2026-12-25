module

public import NHBandPoisson.PoissonOrderedDirections
public import NHBandPoisson.PeriodicNearestProfileCountConditioning

/-! Conditioning on concentric counts changes the radial law while
preserving both independent sequences of angular and physical marks. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace NHBandPoisson

def radialArrivalCount (a : ℕ → ℝ) (t : ℝ) : ℕ :=
  ⌊(∑' r, (Iio t).indicator (1 : ℝ → ℝ≥0∞) (a r)).toReal⌋₊

theorem measurable_radialArrivalCount (t : ℝ) : Measurable (fun a : ℕ → ℝ ↦ radialArrivalCount a t) := by
  have hI : Measurable ((Iio t).indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator measurableSet_Iio
  exact (Measurable.tsum (fun r ↦ hI.comp (measurable_pi_apply r))).ennreal_toReal.nat_floor

theorem PlanarPoissonSample.ae_radialArrivalCount_eq_windowCount (t : ℝ) :
    ∀ᵐ x ∂law, radialArrivalCount (radialAreaArrival x) t = borelWindowCount (radialArea ⁻¹' Iio t) x := by
  let B := radialArea ⁻¹' Iio t
  have hB : MeasurableSet B := continuous_radialArea.measurable measurableSet_Iio
  filter_upwards [ae_atoms_eq_sum_radialSpectralPoint] with x hx
  unfold radialArrivalCount borelWindowCount
  rw [hx, Measure.sum_apply _ hB]
  congr 2
  apply tsum_congr
  intro r
  rw [Measure.dirac_apply' _ hB]
  rfl

namespace MarkedPoissonSample

def radialAreaState (x : State) : PlanarPoissonSample.AreaState :=
  PlanarPoissonSample.areaState (forgetLocations x)

theorem measurable_radialAreaState : Measurable radialAreaState :=
  PlanarPoissonSample.measurable_areaState.comp measurable_forgetLocations

def radialStateAndMarks (x : State) :
    (PlanarPoissonSample.AreaState × (ℕ → PlanarDirection)) × (ℕ → ℝ) :=
  ((radialAreaState x, PlanarPoissonSample.nearestDirections (forgetLocations x)), nearestLocationMarks x)

theorem measurable_radialStateAndMarks : Measurable radialStateAndMarks := by
  have hLocations : Measurable nearestLocationMarks :=
    (measurable_readSelectedLocations PlanarPoissonSample.measurable_radialLabel).comp
      (measurable_forgetLocations.prodMk measurable_locationArray)
  exact (measurable_radialAreaState.prodMk
    (PlanarPoissonSample.measurable_nearestDirections.comp measurable_forgetLocations)).prodMk hLocations

theorem map_law_radialStateAndMarks :
    law.map radialStateAndMarks =
      (PlanarPoissonSample.areaStateLaw.prod (Measure.infinitePi (fun _ : ℕ ↦ uniformPlanarDirectionLaw))).prod
        (Measure.infinitePi (fun _ : ℕ ↦ uniformBlockLocationLaw)) := by
  let F (x : State) := (forgetLocations x, nearestLocationMarks x)
  let G (y : PlanarPoissonSample.State) := (PlanarPoissonSample.areaState y, PlanarPoissonSample.nearestDirections y)
  have hF : Measurable F := measurable_forgetLocations.prodMk
    ((measurable_readSelectedLocations PlanarPoissonSample.measurable_radialLabel).comp
      (measurable_forgetLocations.prodMk measurable_locationArray))
  have hG : Measurable G := PlanarPoissonSample.measurable_areaState.prodMk PlanarPoissonSample.measurable_nearestDirections
  change law.map (Prod.map G (id : (ℕ → ℝ) → (ℕ → ℝ)) ∘ F) = _
  rw [← Measure.map_map (hG.prodMap measurable_id) hF, map_law_nearestLocationMarks,
    ← Measure.map_prod_map _ _ hG measurable_id, Measure.map_id, PlanarPoissonSample.map_law_areaState_nearestDirections]

theorem map_cond_law_radialStateAndMarks {E : Set PlanarPoissonSample.AreaState} (hE : MeasurableSet E) :
    (cond law (radialAreaState ⁻¹' E)).map radialStateAndMarks =
      ((cond PlanarPoissonSample.areaStateLaw E).prod
        (Measure.infinitePi (fun _ : ℕ ↦ uniformPlanarDirectionLaw))).prod
          (Measure.infinitePi (fun _ : ℕ ↦ uniformBlockLocationLaw)) := by
  have hF : MeasurePreserving radialStateAndMarks law
      ((PlanarPoissonSample.areaStateLaw.prod (Measure.infinitePi (fun _ : ℕ ↦ uniformPlanarDirectionLaw))).prod
        (Measure.infinitePi (fun _ : ℕ ↦ uniformBlockLocationLaw))) :=
    ⟨measurable_radialStateAndMarks, map_law_radialStateAndMarks⟩
  change (cond law (radialStateAndMarks ⁻¹' (Prod.fst ⁻¹' (Prod.fst ⁻¹' E)))).map radialStateAndMarks = _
  rw [cond_map_of_measurePreserving hF (measurable_fst (measurable_fst hE)),
    cond_prod_preimage_fst, cond_prod_preimage_fst]

def radialStateCountVectorEvent {q : ℕ} (t : Fin q → ℝ) (C : Set (Fin q → ℕ)) :
    Set PlanarPoissonSample.AreaState :=
  {a | (fun i ↦ radialArrivalCount (PlanarPoissonSample.sortedAreaStateArrival a) (t i)) ∈ C}

theorem measurableSet_radialStateCountVectorEvent {q : ℕ} (t : Fin q → ℝ) (C : Set (Fin q → ℕ)) :
    MeasurableSet (radialStateCountVectorEvent t C) :=
  (Measurable.of_eval (fun i ↦ (measurable_radialArrivalCount (t i)).comp
    PlanarPoissonSample.measurable_sortedAreaStateArrival)) C.to_countable.measurableSet

theorem ae_radialCountVectorEvent_eq_preimage {q : ℕ} (t : Fin q → ℝ) (C : Set (Fin q → ℕ)) :
    poissonSpectralCountVectorEvent (fun i ↦ radialArea ⁻¹' Iio (t i)) C =ᵐ[law]
      radialAreaState ⁻¹' radialStateCountVectorEvent t C := by
  have hCount (i : Fin q) : ∀ᵐ x ∂law,
      radialArrivalCount (PlanarPoissonSample.radialAreaArrival (forgetLocations x)) (t i) =
        spectralWindowCount (radialArea ⁻¹' Iio (t i)) x :=
    ae_of_ae_map measurable_forgetLocations.aemeasurable
      (map_law_forgetLocations.symm ▸ PlanarPoissonSample.ae_radialArrivalCount_eq_windowCount (t i))
  filter_upwards [ae_all_iff.mpr hCount] with x hx
  apply propext
  change (fun i ↦ spectralWindowCount (radialArea ⁻¹' Iio (t i)) x) ∈ C ↔
    (fun i ↦ radialArrivalCount (PlanarPoissonSample.sortedAreaStateArrival (radialAreaState x)) (t i)) ∈ C
  rw [radialAreaState, PlanarPoissonSample.sortedAreaStateArrival_areaState, funext hx]

theorem map_cond_law_radialCountVectorEvent_marks {q : ℕ} (t : Fin q → ℝ) (C : Set (Fin q → ℕ)) :
    (cond law (poissonSpectralCountVectorEvent (fun i ↦ radialArea ⁻¹' Iio (t i)) C)).map radialStateAndMarks =
      ((cond PlanarPoissonSample.areaStateLaw (radialStateCountVectorEvent t C)).prod
        (Measure.infinitePi (fun _ : ℕ ↦ uniformPlanarDirectionLaw))).prod
          (Measure.infinitePi (fun _ : ℕ ↦ uniformBlockLocationLaw)) := by
  have he := ae_radialCountVectorEvent_eq_preimage t C
  have hCond : cond law (poissonSpectralCountVectorEvent (fun i ↦ radialArea ⁻¹' Iio (t i)) C) =
      cond law (radialAreaState ⁻¹' radialStateCountVectorEvent t C) := by
    unfold ProbabilityTheory.cond
    rw [measure_congr he, Measure.restrict_congr_set he]
  rw [hCond, map_cond_law_radialStateAndMarks (measurableSet_radialStateCountVectorEvent t C)]

end MarkedPoissonSample

end NHBandPoisson
