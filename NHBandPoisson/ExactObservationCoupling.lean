module

public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! Equal observation laws admit an exact coupling of their source
samples through the conditional kernel of one observation. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace NHBandPoisson

theorem exists_exactObservationCoupling {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Y] [MeasurableEq Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {f : X → Z} {g : Y → Z} (hf : Measurable f) (hg : Measurable g)
    (hEq : μ.map f = ν.map g) :
    ∃ P : Measure (X × Y), P.map Prod.fst = μ ∧ P.map Prod.snd = ν ∧
      ∀ᵐ p ∂P, f p.1 = g p.2 := by
  letI : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  let G (y : Y) := (g y, y)
  have hG : Measurable G := hg.prodMk measurable_id
  let ρ := ν.map G
  haveI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance
  have hρ : ρ.fst = μ.map f := by
    unfold ρ Measure.fst
    rw [Measure.map_map measurable_fst hG, hEq]
    rfl
  let κ := ρ.condKernel
  let P := μ ⊗ₘ κ.comap f hf
  let F (p : X × Y) := (f p.1, p.2)
  have hF : Measurable F := (hf.comp measurable_fst).prodMk measurable_snd
  have hP : P.map F = ρ := by
    ext s hs
    rw [Measure.map_apply hF hs]
    change (μ ⊗ₘ κ.comap f hf) (F ⁻¹' s) = ρ s
    rw [Measure.compProd_apply (hF hs), ← ρ.disintegrate κ,
      Measure.compProd_apply hs, hρ]
    rw [lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
    rfl
  refine ⟨P, ?_, ?_, ?_⟩
  · exact Measure.fst_compProd _ _
  · change P.map (Prod.snd ∘ F) = ν
    rw [← Measure.map_map measurable_snd hF, hP]
    change (ν.map G).map Prod.snd = ν
    rw [Measure.map_map measurable_snd hG]
    exact Measure.map_id
  · have hGraph : ∀ᵐ z ∂ρ, z.1 = g z.2 :=
      (ae_map_iff hG.aemeasurable (measurableSet_eq_fun measurable_fst (hg.comp measurable_snd))).mpr
        (ae_of_all _ fun _ ↦ rfl)
    exact ae_of_ae_map hF.aemeasurable (hP.symm ▸ hGraph)

end NHBandPoisson
