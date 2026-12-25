module

public import PeriodicBands.SignedFairSmallBall
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.Basic

/-! # Fair-product scalar concentration on arbitrary finite coordinate sets -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem iid_fair_coordinate_restriction_measurePreserving
    {ι κ : Type*} [Fintype ι] [Fintype κ] (f : κ → ι) (hf : Function.Injective f) :
    MeasurePreserving (fun x : ι → Bool => fun j => x (f j))
      (EllipticLaw.subsetSamplingMeasure fairChoiceParameter)
      (EllipticLaw.subsetSamplingMeasure fairChoiceParameter) := by
  refine ⟨measurable_of_finite _, ?_⟩
  have hInd : iIndepFun (fun i : ι => fun x : ι → Bool => x i)
      (EllipticLaw.subsetSamplingMeasure fairChoiceParameter) :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  have hMap := (hInd.precomp hf).map_fun_eq_pi_map
    (fun j => (measurable_pi_apply (f j)).aemeasurable)
  simpa only [EllipticLaw.subsetSamplingMeasure,
    (measurePreserving_eval (fun _ : ι => bernoulliMeasure true false fairChoiceParameter) _).map_eq] using hMap

theorem sampledMass_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (a : ι → ℝ) (ω : ι → Bool) :
    EllipticLaw.sampledMass (fun j => a (e j)) (fun j => ω (e j)) =
      EllipticLaw.sampledMass a ω := by
  exact Equiv.sum_comp e (fun i => a i * EllipticLaw.bernoulliBit (ω i))

theorem signed_fair_scalar_smallBall_finite {ι : Type*} [Fintype ι] (a : ι → ℝ) {u β : ℝ}
    (hβ : 0 < β) (ha : ∀ i, β ≤ |a i|) :
    (EllipticLaw.subsetSamplingMeasure fairChoiceParameter).real
      {ω | |EllipticLaw.sampledMass a ω - u| < β / 2} ≤
      Real.sqrt 2 / Real.sqrt (Fintype.card ι + 1) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f : (ι → Bool) → Fin (Fintype.card ι) → Bool := fun ω j => ω (e j)
  have hmp := iid_fair_coordinate_restriction_measurePreserving e e.injective
  have hMeas : MeasurableSet {ω : Fin (Fintype.card ι) → Bool |
      |EllipticLaw.sampledMass (fun j => a (e j)) ω - u| < β / 2} := (Set.toFinite _).measurableSet
  have he := congrArg ENNReal.toReal (hmp.measure_preimage hMeas.nullMeasurableSet)
  have hId (ω : ι → Bool) : EllipticLaw.sampledMass (fun j => a (e j)) (f ω) =
      EllipticLaw.sampledMass a ω := sampledMass_reindex e a ω
  have hSet : f ⁻¹' {ω | |EllipticLaw.sampledMass (fun j => a (e j)) ω - u| < β / 2} =
      {ω | |EllipticLaw.sampledMass a ω - u| < β / 2} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_setOf_eq, hId]
  change (EllipticLaw.subsetSamplingMeasure fairChoiceParameter).real (f ⁻¹' _) = _ at he
  rw [hSet] at he
  exact he.trans_le (signed_fair_product_scalar_smallBall _ hβ (fun j => ha (e j)))

end PeriodicBands
