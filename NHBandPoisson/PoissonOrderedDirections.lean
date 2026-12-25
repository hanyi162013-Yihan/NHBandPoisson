module

public import NHBandPoisson.PoissonAreaStateRadialOrder
public import NHBandPoisson.PoissonRadialGapLaw

/-! The angular directions and physical locations stay independent
of one another and of all radial spacings after sorting. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Function
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def nearestDirections (x : State) (r : ℕ) : PlanarDirection :=
  planarDirection (radialSpectralPoint x r)

theorem measurable_nearestDirections : Measurable nearestDirections :=
  Measurable.of_eval fun r ↦ measurable_planarDirection.comp (measurable_radialSpectralPoint r)

theorem map_law_areaState_nearestDirections :
    law.map (fun x ↦ (areaState x, nearestDirections x)) =
      areaStateLaw.prod (Measure.infinitePi (fun _ : ℕ ↦ uniformPlanarDirectionLaw)) := by
  let F (x : State) := (areaState x, directionArray x)
  let G (p : AreaState × (ℕ → ℕ → PlanarDirection)) :=
    (p.1, readSelectedArray areaStateRadialLabel p)
  have hF : Measurable F := measurable_areaState.prodMk measurable_directionArray
  have hG : Measurable G := measurable_fst.prodMk (measurable_readSelectedArray measurable_areaStateRadialLabel)
  have he : (fun x ↦ (areaState x, nearestDirections x)) = G ∘ F := by
    funext x
    apply Prod.ext
    · rfl
    funext r
    change planarDirection (labelSpectralPoint x (radialLabel x r)) =
      planarDirection (labelSpectralPoint x (areaStateRadialLabel (areaState x) r))
    rw [areaStateRadialLabel_eq]
  rw [he, ← Measure.map_map hG hF, map_law_separateAreaDirection]
  exact map_prod_selectedArray areaStateLaw uniformPlanarDirectionLaw areaStateRadialLabel
    measurable_areaStateRadialLabel ae_areaStateRadialLabel_injective

def sortedAreaStateArrival (a : AreaState) : ℕ → ℝ :=
  readSelectedArray areaStateRadialLabel (a, fun m ↦ (a m).2)

theorem measurable_sortedAreaStateArrival : Measurable sortedAreaStateArrival :=
  (measurable_readSelectedArray measurable_areaStateRadialLabel).comp
    (measurable_id.prodMk (Measurable.of_eval fun m ↦ measurable_snd.comp (measurable_pi_apply m)))

theorem sortedAreaStateArrival_areaState (x : State) :
    sortedAreaStateArrival (areaState x) = radialAreaArrival x := by
  funext r
  change radialArea (labelSpectralPoint x (areaStateRadialLabel (areaState x) r)) =
    radialArea (labelSpectralPoint x (radialLabel x r))
  rw [areaStateRadialLabel_eq]

theorem map_law_radialAreaGaps_and_directions :
    law.map (fun x ↦ (radialAreaGap x, nearestDirections x)) =
      (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).prod
        (Measure.infinitePi (fun _ : ℕ ↦ uniformPlanarDirectionLaw)) := by
  let F (x : State) := (areaState x, nearestDirections x)
  let D := radialAreaDifferences ∘ sortedAreaStateArrival
  let G := Prod.map D (id : (ℕ → PlanarDirection) → (ℕ → PlanarDirection))
  have hF : Measurable F := measurable_areaState.prodMk measurable_nearestDirections
  have hD : Measurable D := continuous_radialAreaDifferences.measurable.comp measurable_sortedAreaStateArrival
  have hG : Measurable G := hD.prodMap measurable_id
  have he : (fun x ↦ (radialAreaGap x, nearestDirections x)) = G ∘ F := by
    funext x
    apply Prod.ext
    · change radialAreaGap x = radialAreaDifferences (sortedAreaStateArrival (areaState x))
      rw [sortedAreaStateArrival_areaState]
      rfl
    · rfl
  have hArea : areaStateLaw.map D = Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1) := by
    rw [← map_law_areaState, Measure.map_map hD measurable_areaState]
    rw [show D ∘ areaState = radialAreaGap from funext fun x ↦ by
      change radialAreaDifferences (sortedAreaStateArrival (areaState x)) = radialAreaGap x
      rw [sortedAreaStateArrival_areaState]
      rfl]
    exact map_law_radialAreaGaps
  rw [he, ← Measure.map_map hG hF, map_law_areaState_nearestDirections]
  change (_ : Measure (AreaState × (ℕ → PlanarDirection))).map (Prod.map D id) = _
  rw [← Measure.map_prod_map _ _ hD measurable_id, Measure.map_id, hArea]

theorem ae_radialSpectralPoint_ne_zero : ∀ᵐ x ∂law, ∀ r, radialSpectralPoint x r ≠ 0 := by
  have h : ∀ᵐ x ∂law, ∀ m j : ℕ, ((x m).2 j).val ≠ 0 := by
    rw [ae_all_iff]
    intro m
    exact (measurePreserving_eval_infinitePi PlanarPoissonWindow.law m).quasiMeasurePreserving.ae
      (PlanarPoissonWindow.ae_law_all_positions_avoid_null m (measurableSet_singleton (0 : ℂ))
        (measure_singleton (0 : ℂ)))
  exact h.mono fun x hx r ↦ hx (radialLabel x r).1 (radialLabel x r).2

end NHBandPoisson.PlanarPoissonSample

namespace NHBandPoisson.MarkedPoissonSample

theorem map_law_gaps_directions_locations :
    law.map (fun x ↦ ((PlanarPoissonSample.radialAreaGap (forgetLocations x),
      PlanarPoissonSample.nearestDirections (forgetLocations x)), nearestLocationMarks x)) =
      ((Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).prod
        (Measure.infinitePi (fun _ : ℕ ↦ uniformPlanarDirectionLaw))).prod
        (Measure.infinitePi (fun _ : ℕ ↦ uniformBlockLocationLaw)) := by
  let F (x : State) := (forgetLocations x, nearestLocationMarks x)
  let D (y : PlanarPoissonSample.State) := (PlanarPoissonSample.radialAreaGap y, PlanarPoissonSample.nearestDirections y)
  have hD : Measurable D := PlanarPoissonSample.measurable_radialAreaGaps.prodMk PlanarPoissonSample.measurable_nearestDirections
  have hF : Measurable F := measurable_forgetLocations.prodMk
    ((measurable_readSelectedLocations PlanarPoissonSample.measurable_radialLabel).comp
      (measurable_forgetLocations.prodMk measurable_locationArray))
  change law.map (Prod.map D (id : (ℕ → ℝ) → (ℕ → ℝ)) ∘ F) = _
  rw [← Measure.map_map (hD.prodMap measurable_id) hF, map_law_nearestLocationMarks,
    ← Measure.map_prod_map _ _ hD measurable_id, Measure.map_id, PlanarPoissonSample.map_law_radialAreaGaps_and_directions]

end NHBandPoisson.MarkedPoissonSample
