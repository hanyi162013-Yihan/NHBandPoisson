module

public import NHBandPoisson.PoissonRelativeRadialFamilyMarks
public import Mathlib.Probability.Independence.InfinitePi

/-! Relative to any one ranked Poisson location, all other locations
on the circle remain independent Haar points and independent of the
reference mark and the entire spectral state. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped Topology

namespace NHBandPoisson

abbrev OtherNaturalRanks (r : ℕ) := {j : ℕ // j ≠ r}

theorem map_infinitePi_eval_and_otherRanks {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (r : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ ν)).map (fun u ↦ (u r, fun j : OtherNaturalRanks r ↦ u j.val)) =
      ν.prod (Measure.infinitePi (fun _ : OtherNaturalRanks r ↦ ν)) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let S : Set ℕ := {r}
  let T : Set ℕ := {j | j ≠ r}
  have hDis : Disjoint S T := by
    rw [Set.disjoint_left]
    exact fun _ hr ht ↦ ht hr
  have hI : iIndepFun (fun i (u : ℕ → X) ↦ u i) P :=
    iIndepFun_infinitePi (fun _ ↦ measurable_id)
  let r₀ : S := ⟨r, mem_singleton r⟩
  have h := (hI.indepFun_set S T hDis (fun i ↦ measurable_pi_apply i)).comp
    (measurable_pi_apply r₀) measurable_id
  have hMap := h.map_prod_eq_prod_map_map (measurable_pi_apply r).aemeasurable
    (Measurable.of_eval fun j : T ↦ measurable_pi_apply j.val).aemeasurable
  change P.map (fun u ↦ (u r, fun j : OtherNaturalRanks r ↦ u j.val)) =
    (P.map (fun u ↦ u r)).prod (P.map T.domRestrict) at hMap
  rwa [show P.map (fun u ↦ u r) = ν from Measure.infinitePi_map_eval _ r,
    show P.map T.domRestrict = _ from Measure.infinitePi_map_restrict' _] at hMap

def naturalReferenceAndOffsets (r : ℕ) (u : ℕ → ℝ) : ℝ × (OtherNaturalRanks r → UnitAddCircle) :=
  (u r, fun j ↦ (↑(u j.val - u r) : UnitAddCircle))

theorem continuous_naturalReferenceAndOffsets (r : ℕ) : Continuous (naturalReferenceAndOffsets r) :=
  (continuous_apply r).prodMk (continuous_pi fun j ↦
    (AddCircle.continuous_mk' 1).comp ((continuous_apply j.val).sub (continuous_apply r)))

theorem map_uniformInfiniteFamily_naturalReferenceAndOffsets (r : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ uniformBlockLocationLaw)).map (naturalReferenceAndOffsets r) =
      uniformBlockLocationLaw.prod (Measure.infinitePi (fun _ : OtherNaturalRanks r ↦ (volume : Measure UnitAddCircle))) := by
  let μ := uniformBlockLocationLaw
  let ν := Measure.infinitePi (fun _ : OtherNaturalRanks r ↦ μ)
  let κ := Measure.infinitePi (fun _ : OtherNaturalRanks r ↦ (volume : Measure UnitAddCircle))
  let f (u : ℕ → ℝ) := (u r, fun j : OtherNaturalRanks r ↦ u j.val)
  let g (p : ℝ × (OtherNaturalRanks r → ℝ)) (j : OtherNaturalRanks r) := (↑(p.2 j - p.1) : UnitAddCircle)
  have hf : Measurable f := (measurable_pi_apply r).prodMk (Measurable.of_eval fun j ↦ measurable_pi_apply j.val)
  have hCoe : Measurable ((↑) : ℝ → UnitAddCircle) := (UnitAddCircle.measurePreserving_mk 0).measurable
  have hg : Measurable g := Measurable.of_eval fun j ↦ hCoe.comp
    (((measurable_pi_apply j).comp measurable_snd).sub measurable_fst)
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hν : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : OtherNaturalRanks r ↦ μ)))
  have hκ : IsProbabilityMeasure κ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi
    (fun _ : OtherNaturalRanks r ↦ (volume : Measure UnitAddCircle))))
  have hMaps (t : ℝ) : ν.map (fun u ↦ g (t, u)) = κ := by
    change (Measure.infinitePi (fun _ : OtherNaturalRanks r ↦ μ)).map (fun u j ↦ (↑(u j - t) : UnitAddCircle)) = κ
    have hM : Measurable (fun u : ℝ ↦ (↑(u - t) : UnitAddCircle)) := hCoe.comp (measurable_id.sub_const t)
    rw [Measure.infinitePi_map_pi _ (fun _ ↦ hM)]
    simp only [μ, κ, map_uniformBlockLocationLaw_toUnitAddCircle_sub]
  change (Measure.infinitePi (fun _ : ℕ ↦ μ)).map ((fun p ↦ (p.1, g p)) ∘ f) = _
  rw [← Measure.map_map (measurable_fst.prodMk hg) hf, map_infinitePi_eval_and_otherRanks μ r]
  exact map_prod_state_dependent_readout μ ν κ g hg (ae_of_all _ hMaps)

namespace MarkedPoissonSample

theorem map_law_poissonRelativeReferenceAndOffsets (r : ℕ) :
    law.map (fun x ↦ (forgetLocations x, naturalReferenceAndOffsets r (nearestLocationMarks x))) =
      PlanarPoissonSample.law.prod (uniformBlockLocationLaw.prod
        (Measure.infinitePi (fun _ : OtherNaturalRanks r ↦ (volume : Measure UnitAddCircle)))) := by
  let F (x : State) := (forgetLocations x, nearestLocationMarks x)
  have hF : Measurable F := measurable_forgetLocations.prodMk
    ((measurable_readSelectedLocations PlanarPoissonSample.measurable_radialLabel).comp
      (measurable_forgetLocations.prodMk measurable_locationArray))
  have hG := (continuous_naturalReferenceAndOffsets r).measurable
  change law.map (Prod.map id (naturalReferenceAndOffsets r) ∘ F) = _
  rw [← Measure.map_map (measurable_id.prodMap hG) hF, show law.map F = _ from map_law_nearestLocationMarks,
    ← Measure.map_prod_map _ _ measurable_id hG, Measure.map_id, map_uniformInfiniteFamily_naturalReferenceAndOffsets]

end MarkedPoissonSample

end NHBandPoisson
