module

public import NHBandPoisson.ProductProbabilityVariation

/-! Compare the joint law of several count maps with a target
that repeats the same count vector in every coordinate. -/

@[expose] public section

open MeasureTheory Set

namespace NHBandPoisson

theorem abs_jointLaw_sub_sharedTarget_le
    {Ω Y C K : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace K]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Y)
    {F : Ω → C → K} {f : Ω → K} {g : Y → K}
    (hF : Measurable F) (hf : Measurable f) (hg : Measurable g)
    {ε : ℝ} (hVar : ∀ S : Set K, MeasurableSet S → |(μ.map f).real S-(ν.map g).real S|≤ε)
    {T : Set (C → K)} (hT : MeasurableSet T) :
    |(μ.map F).real T-(ν.map (fun y (_ : C) ↦ g y)).real T|≤
      μ.real {x | ∃ c,F x c≠f x}+ε := by
  let diagonal (k : K) (_ : C) := k
  have hD : Measurable diagonal := Measurable.of_eval fun _ ↦ measurable_id
  have hFirst : |(μ.map F).real T-(μ.map (diagonal ∘ f)).real T|≤μ.real {x | ∃ c,F x c≠f x} := by
    apply abs_measureReal_map_sub_le_of_agree_outside μ hF (hD.comp hf) hT
    intro x hx
    funext c
    by_contra hc
    exact hx ⟨c,hc⟩
  have hLast : |(μ.map (diagonal ∘ f)).real T-(ν.map (diagonal ∘ g)).real T|≤ε := by
    rw [← Measure.map_map hD hf,← Measure.map_map hD hg,Measure.real,Measure.real,
      Measure.map_apply hD hT,Measure.map_apply hD hT,← Measure.real,← Measure.real]
    exact hVar _ (hD hT)
  exact (abs_sub_le _ ((μ.map (diagonal ∘ f)).real T) _).trans (add_le_add hFirst hLast)

end NHBandPoisson
