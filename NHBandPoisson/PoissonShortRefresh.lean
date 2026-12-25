module

public import NHBandPoisson.PoissonShortFrame

/-! Average the conditional comparison over the exterior of each
of the two endpoint rows. This works for every nonnegative Borel test
of the ratio, including powers larger than one. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


local notation "E" => (Function.Embedding.refl (Site W n))
local notation "μ" => (openMatrixLaw W n)

variable {w : ℂ} {K : ℝ}

theorem poisson_short_refresh (hW : 0 < W) (hw : ‖w‖^2 ≤ 1)
    (hchange : PoissonShortChange W K)
    (i : Site W n) (a k : Fin n)
    (D₀ D₁ : BandMatrix W n → BandMatrix W n)
    (hD₀ : Measurable D₀) (hD₁ : Measurable D₁)
    (h₀ : ∀ᵐ X ∂μ, (D₀ X).det ≠ 0)
    (h₁ : ∀ᵐ X ∂μ, (D₁ X).det ≠ 0)
    (hs : ∀ᵐ X ∂μ, DirectionSupported E a (D₁ X) ∧ (D₁ X)⁻¹ (a,i.2) i ≠ 0)
    (he₀ : ∀ X Y, D₀ (directionRefresh a (X,Y)) = revisedCoreChange a (D₁ X) 0 Y)
    (he₁ : ∀ X Y, D₁ (directionRefresh a (X,Y)) = revisedCoreChange a (D₁ X) w Y)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ X, f (revisedCoreBlockQuot i k (D₀ X)) ∂μ) ≤
      ENNReal.ofReal K * ∫⁻ X, f (revisedCoreBlockQuot i k (D₁ X)) ∂μ := by
  have hr := directionRefresh_openMatrixLaw (W:=W) a
  have he (D : BandMatrix W n → BandMatrix W n) (hD : Measurable D) :
      (∫⁻ Y, f (revisedCoreBlockQuot i k (D Y)) ∂μ) =
        ∫⁻ X, ∫⁻ Y, f (revisedCoreBlockQuot i k (D (directionRefresh a (X,Y)))) ∂μ ∂μ := by
    have hm : Measurable (fun Y ↦ f (revisedCoreBlockQuot i k (D Y))) := hf.comp ((measurable_revisedCoreBlockQuot i k).comp hD)
    rw [← hr.lintegral_comp hm]
    exact lintegral_prod _ (hm.comp hr.measurable).aemeasurable
  rw [he D₀ hD₀,he D₁ hD₁,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  have h := hr.quasiMeasurePreserving
  filter_upwards [hs,h₁,Measure.ae_ae_of_ae_prod (h.ae h₀),
    Measure.ae_ae_of_ae_prod (h.ae h₁)] with X hs' hT hx hy
  simp only [he₀,he₁] at hx hy ⊢
  exact poisson_short_change_frame hW hw hchange i a k _ hs'.1 hT hs'.2 hx hy hf

theorem poisson_short_transfer (hW : 0 < W) (hn : 2 ≤ n) (hw : ‖w‖^2 ≤ 1)
    (hchange : PoissonShortChange W K)
    (i : Site W n) (hi : revisedCoreEnd i.1) (k : Fin n)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ X, f (revisedCoreBlockQuot i k (revisedCoreCompletion w X)) ∂μ) ≤
      ENNReal.ofReal K * (ENNReal.ofReal K *
        ∫⁻ X, f (revisedCoreBlockQuot i k (shiftedBandMatrix X w)) ∂μ) := by
  obtain ⟨a,ha,he⟩ := revisedCore_other_end hn i hi
  have hₚ := ae_revisedCorePartialShift hW i a w
  have hd := hₚ.mono fun _ h ↦ h.1
  have h₀ := poisson_short_refresh hW hw hchange i i.1 k
    (revisedCoreCompletion w) (revisedCorePartialShift a w)
    (measurable_revisedCoreCompletion W n w) (measurable_revisedCorePartialShift a w)
    (ae_revisedCoreCompletion_det hW w) hd (hₚ.mono fun _ h ↦ h.2)
    (revisedCore_first_refresh i a ha he w) (revisedCore_first_shift i a ha w) hf
  have h₁ := poisson_short_refresh hW hw hchange i a k
    (revisedCorePartialShift a w) (fun X ↦ shiftedBandMatrix X w)
    (measurable_revisedCorePartialShift a w) (continuous_shiftedBandMatrix w).measurable hd
    (ae_open_shiftedBandMatrix_det_ne_zero hW w)
    ((directionReference_open hW i a w).mono fun _ h ↦ ⟨h.1,h.2.2⟩)
    (revisedCore_second_refresh a w) (revisedCore_second_shift a w) hf
  exact h₀.trans (mul_le_mul_of_nonneg_left h₁ zero_le)

end NHBandPoisson
