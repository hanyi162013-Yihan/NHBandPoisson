module

public import PeriodicBands.OriginalRowArrayLaw
public import Mathlib.Probability.Independence.Basic

/-! # Injective coordinate readouts of actual independent product arrays preserve the product law -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

theorem product_coordinate_sampling_measurePreserving {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] (f : κ → ι) (hf : Function.Injective f) :
    MeasurePreserving (fun x : ι → E => fun k => x (f k)) (Measure.pi (fun _ : ι => μ))
      (Measure.pi (fun _ : κ => μ)) := by
  refine ⟨by fun_prop, ?_⟩
  have hIndependent : iIndepFun (fun i (x : ι → E) => x i) (Measure.pi (fun _ : ι => μ)) :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  have hSelected := iIndepFun.precomp hf hIndependent
  have hMap := hSelected.map_fun_eq_pi_map (fun k => (measurable_pi_apply (f k)).aemeasurable)
  have hMarginal (k : κ) : (Measure.pi (fun _ : ι => μ)).map (fun x => x (f k)) = μ :=
    (measurePreserving_eval (fun _ : ι => μ) (f k)).map_eq
  simpa only [hMarginal] using hMap

theorem product_row_coordinate_sampling_measurePreserving {ι κ γ E : Type*}
    [Fintype ι] [Fintype κ] [Fintype γ] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (f : ι → κ → γ) (hf : ∀ i, Function.Injective (f i)) :
    MeasurePreserving (fun x : ι → γ → E => fun i k => x i (f i k))
      (Measure.pi (fun _ : ι => Measure.pi (fun _ : γ => μ)))
      (Measure.pi (fun _ : ι => Measure.pi (fun _ : κ => μ))) := by
  exact measurePreserving_pi (fun _ : ι => Measure.pi (fun _ : γ => μ))
    (fun _ : ι => Measure.pi (fun _ : κ => μ))
    (fun i => product_coordinate_sampling_measurePreserving μ (f i) (hf i))

end PeriodicBands
