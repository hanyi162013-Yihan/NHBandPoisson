module

public import PeriodicBands.OriginalDeepCutProbability

/-! # Selecting coordinates from an independent array with nonidentical laws -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem independent_coordinate_restriction_measurePreserving
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω]
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (f : κ → ι) (hf : Function.Injective f) :
    MeasurePreserving (fun x : ι → Ω => fun j => x (f j)) (Measure.pi μ)
      (Measure.pi (fun j => μ (f j))) := by
  refine ⟨Measurable.of_eval (fun _ => measurable_pi_apply _), ?_⟩
  have hInd : iIndepFun (fun i : ι => fun x : ι → Ω => x i) (Measure.pi μ) :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  have hMap := (hInd.precomp hf).map_fun_eq_pi_map
    (fun j => (measurable_pi_apply (f j)).aemeasurable)
  simpa only [(measurePreserving_eval μ _).map_eq] using hMap

end PeriodicBands
