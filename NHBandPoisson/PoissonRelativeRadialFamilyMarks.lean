module

public import NHBandPoisson.PoissonRadialFamilyMarkProduct
public import NHBandPoisson.PeriodicCircleBlockProfile
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! For distinct ranks, location offsets from one reference are
independent Haar points of the unit circle. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped Classical

namespace NHBandPoisson

theorem map_pi_eval_and_otherCoordinates {I X : Type*} [Fintype I] [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (i₀ : I) :
    (Measure.pi (fun _ : I ↦ ν)).map (fun f ↦ (f i₀, fun i : {j : I // j ≠ i₀} ↦ f i.val)) =
      ν.prod (Measure.pi (fun _ : {j : I // j ≠ i₀} ↦ ν)) := by
  letI : Fintype {j : I // j = i₀} := Subtype.fintype (fun j : I ↦ j = i₀)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ X) (fun i ↦ i = i₀)
  let j₀ : {j : I // j = i₀} := ⟨i₀, rfl⟩
  let g (p : ({i : I // i = i₀} → X) × ({i : I // i ≠ i₀} → X)) := (p.1 j₀, p.2)
  have hG : Measurable g := ((measurable_pi_apply j₀).comp measurable_fst).prodMk measurable_snd
  have hE := measurePreserving_piEquivPiSubtypeProd (α := fun _ : I ↦ X) (fun _ ↦ ν) (fun i ↦ i = i₀)
  change (Measure.pi (fun _ : I ↦ ν)).map (g ∘ e) = _
  rw [← Measure.map_map hG e.measurable, show (Measure.pi (fun _ : I ↦ ν)).map e = _ from hE.map_eq]
  change ((Measure.pi (fun _ : {j : I // j = i₀} ↦ ν)).prod
    (Measure.pi (fun _ : {j : I // j ≠ i₀} ↦ ν))).map (Prod.map (eval j₀) id) = _
  rw [← Measure.map_prod_map _ _ (measurable_pi_apply j₀) measurable_id, Measure.map_id,
    (measurePreserving_eval (fun _ : {j : I // j = i₀} ↦ ν) j₀).map_eq]

theorem map_uniformBlockLocationLaw_toUnitAddCircle :
    uniformBlockLocationLaw.map ((↑) : ℝ → UnitAddCircle) = volume := by
  rw [uniformBlockLocationLaw, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  simpa only [zero_add] using (UnitAddCircle.measurePreserving_mk 0).map_eq

theorem map_uniformBlockLocationLaw_toUnitAddCircle_sub (t : ℝ) :
    uniformBlockLocationLaw.map (fun u : ℝ ↦ (↑(u - t) : UnitAddCircle)) = volume := by
  let g (u : UnitAddCircle) := u - (t : UnitAddCircle)
  have hg : MeasurePreserving g volume volume :=
    measurePreserving_add_right volume (-(t : UnitAddCircle))
  have hCoe : Measurable ((↑) : ℝ → UnitAddCircle) := (UnitAddCircle.measurePreserving_mk 0).measurable
  rw [show (fun u : ℝ ↦ (↑(u - t) : UnitAddCircle)) = g ∘ ((↑) : ℝ → UnitAddCircle) by
    funext u
    exact AddCircle.coe_sub (1 : ℝ) u t,
    ← Measure.map_map hg.measurable hCoe,
    map_uniformBlockLocationLaw_toUnitAddCircle, hg.map_eq]

abbrev OtherRankLabels {k : ℕ} (i₀ : Fin k) := {i : Fin k // i ≠ i₀}

def referenceAndCircleOffsets {k : ℕ} (i₀ : Fin k) (u : Fin k → ℝ) :
    ℝ × (OtherRankLabels i₀ → UnitAddCircle) :=
  (u i₀, fun i ↦ (↑(u i.val - u i₀) : UnitAddCircle))

theorem continuous_referenceAndCircleOffsets {k : ℕ} (i₀ : Fin k) :
    Continuous (referenceAndCircleOffsets i₀) :=
  (continuous_apply i₀).prodMk (continuous_pi fun i ↦
    (AddCircle.continuous_mk' 1).comp ((continuous_apply i.val).sub (continuous_apply i₀)))

theorem map_uniformFamily_referenceAndCircleOffsets {k : ℕ} (i₀ : Fin k) :
    (Measure.pi (fun _ : Fin k ↦ uniformBlockLocationLaw)).map (referenceAndCircleOffsets i₀) =
      uniformBlockLocationLaw.prod (Measure.pi (fun _ : OtherRankLabels i₀ ↦ (volume : Measure UnitAddCircle))) := by
  let μ := uniformBlockLocationLaw
  let ν := Measure.pi (fun _ : OtherRankLabels i₀ ↦ uniformBlockLocationLaw)
  let κ := Measure.pi (fun _ : OtherRankLabels i₀ ↦ (volume : Measure UnitAddCircle))
  let f (u : Fin k → ℝ) := (u i₀, fun i : OtherRankLabels i₀ ↦ u i.val)
  let g (p : ℝ × (OtherRankLabels i₀ → ℝ)) (i : OtherRankLabels i₀) :=
    (↑(p.2 i - p.1) : UnitAddCircle)
  have hf : Measurable f := (measurable_pi_apply i₀).prodMk (Measurable.of_eval fun i ↦ measurable_pi_apply i.val)
  have hCoe : Measurable ((↑) : ℝ → UnitAddCircle) := (UnitAddCircle.measurePreserving_mk 0).measurable
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro i
    have hDiff : Measurable (fun p : ℝ × (OtherRankLabels i₀ → ℝ) ↦ p.2 i - p.1) :=
      ((measurable_pi_apply i).comp measurable_snd).sub measurable_fst
    exact hCoe.comp hDiff
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hκ : IsProbabilityMeasure κ := inferInstanceAs (IsProbabilityMeasure (Measure.pi
    (fun _ : OtherRankLabels i₀ ↦ (volume : Measure UnitAddCircle))))
  have hπ : IsProbabilityMeasure ν := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi (fun _ : OtherRankLabels i₀ ↦ uniformBlockLocationLaw)))
  have hMaps (t : ℝ) : ν.map (fun u ↦ g (t, u)) = κ := by
    change (Measure.pi (fun _ : OtherRankLabels i₀ ↦ uniformBlockLocationLaw)).map
      (fun u i ↦ (↑(u i - t) : UnitAddCircle)) = κ
    have hM : Measurable (fun u : ℝ ↦ (↑(u - t) : UnitAddCircle)) :=
      hCoe.comp (measurable_id.sub_const t)
    rw [Measure.pi_map_pi (fun _ ↦ hM.aemeasurable)]
    simp only [map_uniformBlockLocationLaw_toUnitAddCircle_sub, κ]
  change (Measure.pi (fun _ : Fin k ↦ uniformBlockLocationLaw)).map
    ((fun p ↦ (p.1, g p)) ∘ f) = _
  have hSplit : (Measure.pi (fun _ : Fin k ↦ uniformBlockLocationLaw)).map f = μ.prod ν := by
    convert map_pi_eval_and_otherCoordinates uniformBlockLocationLaw i₀ using 3
  rw [← Measure.map_map (measurable_fst.prodMk hg) hf, hSplit]
  change (μ.prod ν).map (fun p ↦ (p.1, g p)) = μ.prod κ
  exact map_prod_state_dependent_readout μ ν κ g hg (ae_of_all _ hMaps)

abbrev RelativeRadialFamilyMarks {k : ℕ} (i₀ : Fin k) :=
  (Fin k → ℂ) × (ℝ × (OtherRankLabels i₀ → UnitAddCircle))

def relativeRadialFamilyMarks {k : ℕ} (i₀ : Fin k) (p : RadialFamilyMarks k) : RelativeRadialFamilyMarks i₀ :=
  ((separateRadialFamilyMarks p).1, referenceAndCircleOffsets i₀ (separateRadialFamilyMarks p).2)

theorem continuous_relativeRadialFamilyMarks {k : ℕ} (i₀ : Fin k) :
    Continuous (relativeRadialFamilyMarks i₀) :=
  (continuous_pi fun i ↦ continuous_fst.comp (continuous_apply i)).prodMk
    ((continuous_referenceAndCircleOffsets i₀).comp (continuous_pi fun i ↦ continuous_snd.comp (continuous_apply i)))

theorem map_poissonRadialFamilyMarkLaw_relative {k : ℕ} (i₀ : Fin k) (q : Fin k → ℕ) (hq : Injective q) :
    (poissonRadialFamilyMarkLaw q : Measure (RadialFamilyMarks k)).map (relativeRadialFamilyMarks i₀) =
      (PlanarPoissonSample.law.map (fun x i ↦ PlanarPoissonSample.radialSpectralPoint x (q i))).prod
        (uniformBlockLocationLaw.prod (Measure.pi (fun _ : OtherRankLabels i₀ ↦ (volume : Measure UnitAddCircle)))) := by
  let f := referenceAndCircleOffsets i₀
  have hf : Measurable f := (continuous_referenceAndCircleOffsets i₀).measurable
  change (poissonRadialFamilyMarkLaw q : Measure (RadialFamilyMarks k)).map
    (Prod.map id f ∘ separateRadialFamilyMarks) = _
  rw [← Measure.map_map (measurable_id.prodMap hf) measurable_separateRadialFamilyMarks,
    map_poissonRadialFamilyMarkLaw_separate q hq, ← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id,
    map_uniformFamily_referenceAndCircleOffsets]

end NHBandPoisson
