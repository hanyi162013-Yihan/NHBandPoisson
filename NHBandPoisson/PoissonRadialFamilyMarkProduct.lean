module

public import NHBandPoisson.PeriodicSampledFamilyAnchorLimit

/-! Distinct radial ranks have independent uniform physical marks,
independent of the entire ordered spectral state. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Function

namespace NHBandPoisson

def separateRadialFamilyMarks {k : ℕ} (p : RadialFamilyMarks k) : (Fin k → ℂ) × (Fin k → ℝ) :=
  (fun i ↦ (p i).1, fun i ↦ (p i).2)

theorem measurable_separateRadialFamilyMarks {k : ℕ} : Measurable (separateRadialFamilyMarks (k := k)) :=
  (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
    (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))

theorem map_infinitePi_uniformBlockLocation_select {k : ℕ} (q : Fin k → ℕ) (hq : Injective q) :
    (Measure.infinitePi (fun _ : ℕ ↦ uniformBlockLocationLaw)).map (fun u i ↦ u (q i)) =
      Measure.pi (fun _ : Fin k ↦ uniformBlockLocationLaw) := by
  rw [Measure.map_infinitePi_infinitePi_of_inj hq, Measure.infinitePi_eq_pi]

theorem map_law_spectralState_and_radialFamilyLocations {k : ℕ} (q : Fin k → ℕ) (hq : Injective q) :
    MarkedPoissonSample.law.map (fun x ↦ (MarkedPoissonSample.forgetLocations x,
      fun i ↦ (poissonRadialFamilyMarks q x i).2)) =
      PlanarPoissonSample.law.prod (Measure.pi (fun _ : Fin k ↦ uniformBlockLocationLaw)) := by
  let f (x : MarkedPoissonSample.State) := (MarkedPoissonSample.forgetLocations x, MarkedPoissonSample.nearestLocationMarks x)
  let g (u : ℕ → ℝ) (i : Fin k) := u (q i)
  have hg : Measurable g := Measurable.of_eval fun i ↦ measurable_pi_apply (q i)
  have hf : Measurable f := MarkedPoissonSample.measurable_forgetLocations.prodMk
    (Measurable.of_eval fun i ↦ measurable_snd.comp (MarkedPoissonSample.measurable_nearestMarkedPoint i))
  change MarkedPoissonSample.law.map (Prod.map id g ∘ f) = _
  rw [← Measure.map_map (measurable_id.prodMap hg) hf, MarkedPoissonSample.map_law_nearestLocationMarks,
    ← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id,
    map_infinitePi_uniformBlockLocation_select q hq]

theorem map_poissonRadialFamilyMarkLaw_separate {k : ℕ} (q : Fin k → ℕ) (hq : Injective q) :
    (poissonRadialFamilyMarkLaw q : Measure (RadialFamilyMarks k)).map separateRadialFamilyMarks =
      (PlanarPoissonSample.law.map (fun x i ↦ PlanarPoissonSample.radialSpectralPoint x (q i))).prod
        (Measure.pi (fun _ : Fin k ↦ uniformBlockLocationLaw)) := by
  let f (x : MarkedPoissonSample.State) :=
    (MarkedPoissonSample.forgetLocations x, fun i ↦ (poissonRadialFamilyMarks q x i).2)
  let g (x : PlanarPoissonSample.State) (i : Fin k) := PlanarPoissonSample.radialSpectralPoint x (q i)
  have hg : Measurable g := Measurable.of_eval fun i ↦ PlanarPoissonSample.measurable_radialSpectralPoint (q i)
  have hf : Measurable f := MarkedPoissonSample.measurable_forgetLocations.prodMk
    (Measurable.of_eval fun i ↦ measurable_snd.comp ((measurable_poissonRadialFamilyMarks q).eval (a := i)))
  change (MarkedPoissonSample.law.map (poissonRadialFamilyMarks q)).map separateRadialFamilyMarks = _
  rw [Measure.map_map measurable_separateRadialFamilyMarks (measurable_poissonRadialFamilyMarks q)]
  change MarkedPoissonSample.law.map (Prod.map g id ∘ f) = _
  rw [← Measure.map_map (hg.prodMap measurable_id) hf, map_law_spectralState_and_radialFamilyLocations q hq,
    ← Measure.map_prod_map _ _ hg measurable_id, Measure.map_id]

end NHBandPoisson
