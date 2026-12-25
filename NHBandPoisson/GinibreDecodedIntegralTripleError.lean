module

public import NHBandPoisson.GinibreDecodedIntegralError

/-! The three reference measures can be reassociated before estimating
a signed retained angular integral. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 5400000 in
theorem integrable_and_enorm_ginibreDecodedIntegralTriple_sub_le
    {X R Y : Type*} [MeasurableSpace X] [MeasurableSpace R] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure R) (ω : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsProbabilityMeasure ω]
    (M : Y→ℂ) (hM : Measurable M) (hMI : Integrable M ω)
    (F : X×R×Y→ℂ) (hF : Measurable F) (c : ℂ) {D : ℝ≥0∞} (hD : D≠⊤) :
    let ρ := ω.withDensity (fun y ↦ ‖M y‖ₑ)
    (∫⁻ x : X×R×Y,‖F x-c‖ₑ ∂μ.prod (ν.prod ρ))≤D →
    let G (p : (X×R)×Y) := F (p.1.1,p.1.2,p.2)
    Integrable (fun p : (X×R)×Y ↦ M p.2*G p) ((μ.prod ν).prod ω) ∧
    (∫⁻ p : (X×R)×Y,‖M p.2*G p‖ₑ ∂(μ.prod ν).prod ω)≤
      D+(μ.prod ν) Set.univ*‖c‖ₑ*(∫⁻ y,‖M y‖ₑ ∂ω) ∧
    ‖(∫ p : (X×R)×Y,M p.2*G p ∂(μ.prod ν).prod ω)-((μ.prod ν).real Set.univ:ℂ)*c‖ₑ≤
      D+(μ.prod ν) Set.univ*‖c‖ₑ*(∫⁻ y,‖M y-1‖ₑ ∂ω) := by
  intro ρ hDens G
  let _ : IsFiniteMeasure ρ := by
    unfold ρ
    simp_rw [← ofReal_norm]
    exact isFiniteMeasure_withDensity_ofReal hMI.norm.2
  let T : (X×R)×Y ≃ᵐ X×R×Y := MeasurableEquiv.prodAssoc
  have hG : Measurable G := hF.comp T.measurable
  have hT : MeasurePreserving T ((μ.prod ν).prod ρ) (μ.prod (ν.prod ρ)) :=
    measurePreserving_prodAssoc μ ν ρ
  have hW : Measurable (fun p : X×R×Y ↦ ‖F p-c‖ₑ) := (hF.sub_const c).enorm
  have hL : (∫⁻ p : (X×R)×Y,‖G p-c‖ₑ ∂(μ.prod ν).prod ρ)≤D :=
    (hT.lintegral_comp hW).trans_le hDens
  exact integrable_and_enorm_ginibreDecodedIntegral_sub_le (μ.prod ν) ω M hM hMI G hG c hD hL

end NHBandPoisson
