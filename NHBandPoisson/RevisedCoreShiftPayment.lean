module

public import NHBandPoisson.RevisedCoreShiftFrame

/-! Averaging over the exterior and accounting for the exceptional
energy event in the completed column comparison. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


local notation "μ" => (openMatrixLaw W n)

theorem revisedCore_refresh_payment (a : Fin n)
    (q : BandMatrix W n → ℝ) (hq : Measurable q)
    (D₀ D₁ : BandMatrix W n → BandMatrix W n) (hD₀ : Measurable D₀) (hD₁ : Measurable D₁)
    (U : Set (BandMatrix W n)) (hU : MeasurableSet U) (K : ℝ)
    (h : ∀ᵐ X ∂μ, (∫⁻ Y, ENNReal.ofReal (q
       (D₀ (directionRefresh a (X,Y)))) ∂μ) ≤ ENNReal.ofReal K * ∫⁻ Y, revisedCorePayment W
        (fun Z ↦ q (D₁ (directionRefresh a (X,Z))))
        {Z | directionRefresh a (X,Z) ∈ U} Y ∂μ) :
    (∫⁻ Y, ENNReal.ofReal (q (D₀ Y)) ∂μ) ≤
      ENNReal.ofReal K * ∫⁻ Y, revisedCorePayment W
        (fun X ↦ q (D₁ X)) U Y ∂μ := by
  let F := fun Y ↦ ENNReal.ofReal (q (D₀ Y))
  let G := revisedCorePayment W (fun X ↦ q (D₁ X)) U
  have hf : Measurable F := (hq.comp hD₀).ennreal_ofReal
  have hg : Measurable G := measurable_revisedCorePayment W
    (hq.comp hD₁) hU
  have hr := directionRefresh_openMatrixLaw (W:=W) a
  have he (H : BandMatrix W n → ℝ≥0∞) (hH : Measurable H) :
      (∫⁻ Y, H Y ∂μ) = ∫⁻ X, ∫⁻ Y, H (directionRefresh a (X,Y)) ∂μ ∂μ := by
    rw [← hr.lintegral_comp hH]
    exact lintegral_prod _ (hH.comp hr.measurable).aemeasurable
  rw [he F hf,he G hg,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [h] with X hx
  exact hx

theorem revisedCore_payment_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (W : ℕ) (f : Ω → ℝ) (hf : Measurable f) (hf' : ∀ x, 0 ≤ f x)
    (U : Set Ω) (hU : MeasurableSet U) :
    (∫⁻ Y, revisedCorePayment W f U Y ∂ν) ≤
      (∫⁻ Y, ENNReal.ofReal (f Y + (f Y)^(3/2:ℝ)) ∂ν) +
        ENNReal.ofReal ((W:ℝ)^2) * ν U := by
  have hm : Measurable (fun Y ↦ ENNReal.ofReal (f Y + f Y^(3/2:ℝ))) :=
    (hf.add (hf.pow_const (3/2:ℝ))).ennreal_ofReal
  rw [← lintegral_indicator_const hU,← lintegral_add_left hm]
  apply lintegral_mono
  intro x
  have hx := hf' x
  dsimp only
  rw [revisedCorePayment,ENNReal.ofReal_add hx (by positivity)]
  by_cases hu : x ∈ U
  · rw [indicator_of_mem hu,indicator_of_mem hu,ENNReal.ofReal_add (by positivity) (by positivity)]
    exact le_of_eq (by ac_rfl)
  · rw [indicator_of_notMem hu,indicator_of_notMem hu,add_zero,add_zero]
    exact le_add_of_nonneg_right zero_le

end NHBandPoisson

