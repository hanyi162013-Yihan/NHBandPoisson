module

public import NHBandPoisson.GinibreReferenceProductEnergy

/-! Reference product energy after adding the absolute angular likelihood. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace NHBandPoisson

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

set_option maxHeartbeats 2400000 in
theorem lintegral_pow_ginibreWeightedScalarEnergy_le
    (μ : Measure X) (ν : Measure Y) (ω : Measure Z) [SFinite μ] [SFinite ν] [SFinite ω]
    (hμ : μ Set.univ≤1) (hν : ν Set.univ≤1) (hω : ω Set.univ≤1)
    (w : Z → ℝ≥0∞) (hw : Measurable w)
    (f : X → ℝ) (g : Y → ℝ) (h : Z → ℝ) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf₀ : ∀ x, 0≤f x) (hg₀ : ∀ y, 0≤g y) (hh₀ : ∀ z, 0≤h z)
    {d : ℝ} (hd : 0≤d) (p : ℕ) :
    let m := μ.prod (ν.prod (ω.withDensity w))
    (∫⁻ x : X×Y×Z, ENNReal.ofReal ((f x.1+g x.2.1+h x.2.2+d)^p) ∂m)≤
      (∫⁻ z, (w z)^2 ∂ω)^(1/2:ℝ)*
        (((ENNReal.ofReal ((2:ℝ)^(2*p)))^2)*
          ((∫⁻ x, ENNReal.ofReal ((f x)^(2*p)) ∂μ)+(∫⁻ y, ENNReal.ofReal ((g y)^(2*p)) ∂ν)+
            (∫⁻ z, ENNReal.ofReal ((h z)^(2*p)) ∂ω)+ENNReal.ofReal (d^(2*p))))^(1/2:ℝ) := by
  intro m
  let η := μ.prod (ν.prod ω)
  let W (x : X×Y×Z) := w x.2.2
  let F (x : X×Y×Z) := f x.1+g x.2.1+h x.2.2+d
  have hW : Measurable W := hw.comp (measurable_snd.comp measurable_snd)
  have hF : Measurable F := (((hf.comp measurable_fst).add (hg.comp (measurable_fst.comp measurable_snd))).add
    (hh.comp (measurable_snd.comp measurable_snd))).add_const _
  have hF₀ (x : X×Y×Z) : 0≤F x := add_nonneg (add_nonneg (add_nonneg (hf₀ _) (hg₀ _)) (hh₀ _)) hd
  have hD : m=η.withDensity W := by
    unfold m η
    have hw' : Measurable (fun y : Y×Z ↦ w y.2) := hw.comp measurable_snd
    rw [prod_withDensity_right hw,prod_withDensity_right hw']
  have hW₂ : (∫⁻ x, (W x)^2 ∂η)≤∫⁻ z, (w z)^2 ∂ω := by
    refine (lintegral_snd_ginibre_prod_le μ (ν.prod ω) hμ _ ?_).trans
      (lintegral_snd_ginibre_prod_le ν ω hν _ (hw.pow_const 2))
    exact (hw.pow_const 2).comp measurable_snd
  change (∫⁻ x, ENNReal.ofReal ((F x)^p) ∂m)≤_
  rw [hD]
  exact (lintegral_pow_ginibre_withDensity_le η W F hW hF hF₀ p).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hW₂ (by norm_num)) (ENNReal.rpow_le_rpow
      (lintegral_pow_ginibreReferenceProductEnergy_le μ ν ω hμ hν hω f g h hf hg hh hf₀ hg₀ hh₀ hd (2*p)) (by norm_num)))

set_option maxHeartbeats 2300000 in
theorem lintegral_exp_ginibreWeightedScalarEnergy_le
    (μ : Measure X) (ν : Measure Y) (ω : Measure Z) [SFinite μ] [SFinite ν] [SFinite ω]
    (hμ : μ Set.univ≤1) (hν : ν Set.univ≤1)
    (w : Z → ℝ≥0∞) (hw : Measurable w)
    (f : X → ℝ) (g : Y → ℝ) (h : Z → ℝ) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (a d : ℝ) :
    let m := μ.prod (ν.prod (ω.withDensity w))
    (∫⁻ x : X×Y×Z, ENNReal.ofReal (Real.exp (a*(f x.1+g x.2.1+h x.2.2+d))) ∂m)≤
      (∫⁻ z, (w z)^2 ∂ω)^(1/2:ℝ)*
        (((∫⁻ x, ENNReal.ofReal (Real.exp ((2*a)*f x)) ∂μ)*
          ((∫⁻ y, ENNReal.ofReal (Real.exp ((2*a)*g y)) ∂ν)*
            ((∫⁻ z, ENNReal.ofReal (Real.exp ((2*a)*h z)) ∂ω)*ENNReal.ofReal (Real.exp ((2*a)*d))))))^(1/2:ℝ) := by
  intro m
  let η := μ.prod (ν.prod ω)
  let W (x : X×Y×Z) := w x.2.2
  let F (x : X×Y×Z) := f x.1+g x.2.1+h x.2.2+d
  have hW : Measurable W := hw.comp (measurable_snd.comp measurable_snd)
  have hF : Measurable F := (((hf.comp measurable_fst).add (hg.comp (measurable_fst.comp measurable_snd))).add
    (hh.comp (measurable_snd.comp measurable_snd))).add_const _
  have hD : m=η.withDensity W := by
    unfold m η
    have hw' : Measurable (fun y : Y×Z ↦ w y.2) := hw.comp measurable_snd
    rw [prod_withDensity_right hw,prod_withDensity_right hw']
  have hW₂ : (∫⁻ x, (W x)^2 ∂η)≤∫⁻ z, (w z)^2 ∂ω := by
    refine (lintegral_snd_ginibre_prod_le μ (ν.prod ω) hμ _ ?_).trans
      (lintegral_snd_ginibre_prod_le ν ω hν _ (hw.pow_const 2))
    exact (hw.pow_const 2).comp measurable_snd
  change (∫⁻ x, ENNReal.ofReal (Real.exp (a*F x)) ∂m)≤_
  rw [hD]
  refine (lintegral_exp_ginibre_withDensity_le η W F hW hF a).trans ?_
  rw [show (∫⁻ x, ENNReal.ofReal (Real.exp ((2*a)*F x)) ∂η)=_ from
    lintegral_exp_ginibreReferenceProductEnergy μ ν ω f g h hf hg hh (2*a) d]
  exact mul_le_mul' (ENNReal.rpow_le_rpow hW₂ (by norm_num)) le_rfl

end NHBandPoisson
