module

public import NHBandPoisson.CrossoverCirclePalmProfileMass

/-! The first winding mark is uniform and independent of the
relative displacement between the two winding marks. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace NHBandPoisson

local notation "A" => AddCircle (1:ℝ)
local notation "H" => (AddCircle.haarAddCircle : Measure A)
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

def crossoverRankOneRelativeMarkLaw (T : ℝ≥0) : Measure A :=
  (H).withDensity (fun s ↦ crossoverRankOneMarkDensity T 0 s)

theorem isProbabilityMeasure_crossoverRankOneRelativeMarkLaw {T : ℝ≥0} (hT : 0<T) :
    IsProbabilityMeasure (crossoverRankOneRelativeMarkLaw T) := by
  constructor
  rw [crossoverRankOneRelativeMarkLaw,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,lintegral_crossoverRankOneMarkDensity_right hT]

theorem map_crossoverRankOneMarkLaw_relative (T : ℝ≥0) :
    (crossoverRankOneMarkLaw T).map (fun p : A×A ↦ (p.1,p.2-p.1)) =
      (H).prod (crossoverRankOneRelativeMarkLaw T) := by
  let L (p : A×A) := (p.1,p.2-p.1)
  let a (s : A) := crossoverRankOneMarkDensity T 0 s
  have hL : Measurable L := measurable_fst.prodMk (measurable_snd.sub measurable_fst)
  let ρ := (H).prod H
  have hPres : MeasurePreserving L ρ ρ := by
    refine ⟨hL,?_⟩
    apply Measure.ext_of_lintegral
    intro f hf
    rw [lintegral_map hf hL]
    change (∫⁻ p : A×A,f (L p) ∂(H).prod H)=∫⁻ p : A×A,f p ∂(H).prod H
    rw [lintegral_prod (fun p : A×A ↦ f (L p)) (hf.comp hL).aemeasurable,
      lintegral_prod f hf.aemeasurable]
    refine lintegral_congr fun p ↦ ?_
    change (∫⁻ t : A,f (p,t-p) ∂H)=_
    simp only [sub_eq_add_neg]
    exact lintegral_add_right_eq_self (μ:=H) (fun t : A ↦ f (p,t)) (-p)
  have ha : Measurable a := (measurable_ginibreCircleHeatKernel T⁻¹).comp
    ((measurable_id.sub_const (0:A)).add_const _)
  have hA : (fun p : A×A ↦ crossoverRankOneMarkDensity T p.1 p.2) = (a ∘ Prod.snd) ∘ L := by
    funext p
    simp only [Function.comp_apply,L,a,crossoverRankOneMarkDensity,sub_zero]
  change (ρ.withDensity (fun p : A×A ↦ crossoverRankOneMarkDensity T p.1 p.2)).map L =
    (H).prod ((H).withDensity a)
  rw [hA,map_withDensity_comp_of_measurePreserving hPres (ha.comp measurable_snd),
    prod_withDensity_right ha]
  rfl

theorem map_crossoverHaar_product_add_right (ν : Measure A) [SFinite ν] :
    ((H).prod ν).map (fun p : A×A ↦ (p.1+p.2,p.2)) = (H).prod ν := by
  let L (p : A×A) := (p.1+p.2,p.2)
  have hL : Measurable L := (measurable_fst.add measurable_snd).prodMk measurable_snd
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hL,lintegral_prod_symm (fun p : A×A ↦ f (L p)) (hf.comp hL).aemeasurable,
    lintegral_prod_symm f hf.aemeasurable]
  refine lintegral_congr fun s ↦ ?_
  exact lintegral_add_right_eq_self (μ:=H) (fun t ↦ f (t,s)) s

end NHBandPoisson
