module

public import NHBandPoisson.GinibreDecodedIntegralTripleError
public import NHBandPoisson.GinibreSignedChartAbsoluteMoment

/-! A positive absolute-likelihood moment controls the original
signed angular integral of the corresponding marked observable. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem integrable_and_enorm_ginibreSignedMarkedChart_le
    {X R Y U : Type*} [MeasurableSpace X] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace U]
    (μ : Measure X) (ν : Measure R) (ω : Measure Y) (η : Measure U)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsProbabilityMeasure ω]
    (M : Y→ℂ) (hM : Measurable M) (hMI : Integrable M ω)
    (γ : Y→U) (hγ : Measurable γ) (c : ℂ)
    (A : U→ℂ) (hA : Measurable A) (F : (X×R)×U→ℂ) (hF : Measurable F)
    (hTransport : ∀ g : (X×R)×U→ℂ, Measurable g →
      Integrable (fun y : (X×R)×Y ↦ (c*M y.2)*g (y.1,γ y.2)) ((μ.prod ν).prod ω) →
      Integrable (fun x : (X×R)×U ↦ A x.2*g x) ((μ.prod ν).prod η) ∧
      (∫ x : (X×R)×U,A x.2*g x ∂(μ.prod ν).prod η)=
        ∫ y : (X×R)×Y,(c*M y.2)*g (y.1,γ y.2) ∂(μ.prod ν).prod ω)
    {D : ℝ≥0∞} (hD : D≠⊤)
    (hL : (∫⁻ p : X×R×Y,‖F ((p.1,p.2.1),γ p.2.2)‖ₑ ∂μ.prod
      (ν.prod (ω.withDensity (fun y ↦ ‖M y‖ₑ))))≤D) :
    Integrable (fun x : (X×R)×U ↦ A x.2*F x) ((μ.prod ν).prod η) ∧
    (∫⁻ x : (X×R)×U,‖A x.2*F x‖ₑ ∂(μ.prod ν).prod η)≤‖c‖ₑ*D := by
  let Q (x : X×R×Y) := F ((x.1,x.2.1),γ x.2.2)
  have hQ : Measurable Q := hF.comp
    ((measurable_fst.prodMk measurable_snd.fst).prodMk (hγ.comp measurable_snd.snd))
  have hd : (∫⁻ x : X×R×Y,‖Q x-0‖ₑ ∂μ.prod
      (ν.prod (ω.withDensity (fun y ↦ ‖M y‖ₑ))))≤D := by simpa only [Q,sub_zero] using hL
  obtain ⟨hI,hAbs,_⟩ := integrable_and_enorm_ginibreDecodedIntegralTriple_sub_le μ ν ω M hM hMI Q hQ 0 hD hd
  have H (g : (X×R)×U→ℂ) (hg : Measurable g)
      (hJ : Integrable (fun y : (X×R)×Y ↦ M y.2*g (y.1,γ y.2)) ((μ.prod ν).prod ω)) :
      Integrable (fun x : (X×R)×U ↦ A x.2*g x) ((μ.prod ν).prod η) ∧
      (∫ x : (X×R)×U,A x.2*g x ∂(μ.prod ν).prod η)=
        c*(∫ y : (X×R)×Y,M y.2*g (y.1,γ y.2) ∂(μ.prod ν).prod ω) := by
    obtain ⟨hOrb,hEq⟩ := hTransport g hg (by simpa only [mul_assoc] using hJ.const_mul c)
    exact ⟨hOrb,by simpa only [mul_assoc,integral_const_mul] using hEq⟩
  exact ⟨(H F hF hI).1,
    (lintegral_enorm_ginibreSignedChart_product_le (μ.prod ν) η ω γ A hA M hM F hF c hγ H hI).trans
      (mul_le_mul' le_rfl (by simpa only [Q,enorm_zero,mul_zero,zero_mul,add_zero] using hAbs))⟩

end NHBandPoisson
