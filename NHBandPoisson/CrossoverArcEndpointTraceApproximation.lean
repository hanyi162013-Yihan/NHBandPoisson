module

public import NHBandPoisson.CrossoverArcEndpointTraceMeasurable

/-! Pointwise test approximation passes expectation bounds for finite
cofactor traces to Borel tests, by Fatou's inequality. -/

@[expose] public noncomputable section

open Filter MeasureTheory Polynomial
open scoped ENNReal Topology BigOperators

namespace NHBandPoisson

variable {W L : ℕ}
local notation "I" => Site W L
local notation "M" => BandMatrix W L

theorem tendsto_crossoverArcEndpointTrace_of_pointwise
    (U : Finset I) (X : M) (H η : I→ℂ) (ε : ℂ) {f : ℕ→ℂ→ℂ} {g : ℂ→ℂ}
    (hfg : ∀ z,Tendsto (fun n ↦ f n z) atTop (𝓝 (g z))) :
    Tendsto (fun n ↦ crossoverArcEndpointTrace U X H η ε (f n)) atTop
      (𝓝 (crossoverArcEndpointTrace U X H η ε g)) := by
  unfold crossoverArcEndpointTrace crossoverArcRestrictionTrace
  exact tendsto_finsetSum _ (fun z _ ↦ (hfg z).const_mul _)

theorem lintegral_enorm_crossoverArcEndpointTrace_sub_le_of_pointwise
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U V : Finset I) (X : Ω→M) (H H' : Ω→I→ℂ) (η η' : I→ℂ) (ε : ℂ)
    (hX : Measurable X) (hH : Measurable H) (hH' : Measurable H')
    {f : ℕ→ℂ→ℂ} (hf : ∀ n,Measurable (f n)) {g : ℂ→ℂ}
    (hfg : ∀ z,Tendsto (fun n ↦ f n z) atTop (𝓝 (g z))) {C : ℝ≥0∞}
    (hC : ∀ᶠ n in atTop, (∫⁻ p,‖crossoverArcEndpointTrace U (X p) (H p) η ε (f n)-
      crossoverArcEndpointTrace V (X p) (H' p) η' ε (f n)‖ₑ ∂μ)≤C) :
    (∫⁻ p,‖crossoverArcEndpointTrace U (X p) (H p) η ε g-
      crossoverArcEndpointTrace V (X p) (H' p) η' ε g‖ₑ ∂μ)≤C := by
  let F (n : ℕ) (p : Ω) := ‖crossoverArcEndpointTrace U (X p) (H p) η ε (f n)-
    crossoverArcEndpointTrace V (X p) (H' p) η' ε (f n)‖ₑ
  have hF (n : ℕ) : Measurable (F n) :=
    (((measurable_crossoverArcEndpointTrace_jointProfile U η ε (hf n)).comp (hX.prodMk hH)).sub
      ((measurable_crossoverArcEndpointTrace_jointProfile V η' ε (hf n)).comp (hX.prodMk hH'))).enorm
  have hp (p : Ω) : Tendsto (fun n ↦ F n p) atTop
      (𝓝 ‖crossoverArcEndpointTrace U (X p) (H p) η ε g-
        crossoverArcEndpointTrace V (X p) (H' p) η' ε g‖ₑ) :=
    continuous_enorm.continuousAt.tendsto.comp
      ((tendsto_crossoverArcEndpointTrace_of_pointwise U (X p) (H p) η ε hfg).sub
        (tendsto_crossoverArcEndpointTrace_of_pointwise V (X p) (H' p) η' ε hfg))
  simp_rw [← fun p ↦ (hp p).liminf_eq]
  exact (lintegral_liminf_le hF).trans (liminf_le_of_frequently_le' hC.frequently)

end NHBandPoisson
