module

public import NHBandPoisson.CrossoverBrownianShearJointLimit

/-! A joint shear readout that has the canonical fiber laws keeps its
preceding path almost surely. This identifies its law with the
base path paired with the shear output. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

set_option maxHeartbeats 7000000 in
theorem crossoverJointReadoutLaw_eq_base_and_fiber
    [MeasurableEq X] (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Z)
    (G : X×Z→X×Y) (hG : Measurable G) (P : X→ProbabilityMeasure Y)
    (hFib : ∀ᵐ x ∂(μ:Measure X),(ν.map (fun z ↦ G (x,z)))=(P x).map (fun f ↦ (x,f))) :
    ((μ.prod ν).map G=(μ.prod ν).map (fun p ↦ (p.1,(G p).2))) ∧
      ∀ᵐ x ∂(μ:Measure X),ν.map (fun z ↦ (G (x,z)).2)=P x := by
  have hFirst : ∀ᵐ p ∂((μ:Measure X).prod (ν:Measure Z)),(G p).1=p.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hG.fst measurable_fst)).mpr
    filter_upwards [hFib] with x hx
    let J (z : Z) := G (x,z)
    let E (f : Y) := (x,f)
    have hJ : Measurable J := hG.comp (measurable_const.prodMk measurable_id)
    have hE : Measurable E := measurable_const.prodMk measurable_id
    have hA : MeasurableSet {p : X×Y | p.1=x} := measurableSet_eq_fun measurable_fst measurable_const
    have he : ((ν:Measure Z).map J)=(P x:Measure Y).map E := by
      simpa only [ProbabilityMeasure.toMeasure_map] using
        congrArg (fun p : ProbabilityMeasure (X×Y) ↦ (p:Measure (X×Y))) hx
    have ha : ∀ᵐ f ∂(P x:Measure Y),(E f).1=x := ae_of_all _ fun _ ↦ rfl
    have hb := (ae_map_iff hE.aemeasurable hA).mpr ha
    rw [← he] at hb
    exact (ae_map_iff hJ.aemeasurable hA).mp hb
  constructor
  · apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
    exact Measure.map_congr (hFirst.mono fun p hp ↦ Prod.ext hp rfl)
  · filter_upwards [hFib] with x hx
    have hJ : Measurable (fun z : Z ↦ G (x,z)) := hG.comp (measurable_const.prodMk measurable_id)
    have hE : Measurable (fun f : Y ↦ (x,f)) := measurable_const.prodMk measurable_id
    have he : (((ν.map (fun z ↦ G (x,z))).map Prod.snd):Measure Y)=
        ((((P x).map (fun f ↦ (x,f))).map Prod.snd):Measure Y) :=
      congrArg (fun p : ProbabilityMeasure (X×Y) ↦ (p.map Prod.snd:Measure Y)) hx
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map] at he
    rw [Measure.map_map measurable_snd hJ,Measure.map_map measurable_snd hE] at he
    have hid : Prod.snd ∘ (fun f : Y ↦ (x,f))=id := rfl
    rw [hid,Measure.map_id] at he
    exact he

end NHBandPoisson
