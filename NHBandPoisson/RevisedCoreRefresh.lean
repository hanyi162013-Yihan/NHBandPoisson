module

public import NHBandPoisson.RevisedCoreColumnCompare

/-! Averaging a comparison over the exterior, with its error charged
only on an event determined by the exterior rows. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W n N : ℕ} {w : ℂ} {c t : ℝ}
local notation "E" => (Function.Embedding.refl (Site W n))
local notation "μ" => (openMatrixLaw W n)

theorem revisedCore_refresh_bound (a : Fin n) (S A B U : Set (BandMatrix W n))
    (hS : MeasurableSet S) (hA : MeasurableSet A) (hB : MeasurableSet B) (hU : MeasurableSet U)
    (huse : RevisedCoreUsesRows {a}ᶜ S) (K : ℝ≥0∞)
    (h : ∀ᵐ X ∂μ, μ {Y | directionRefresh a (X,Y) ∈ A} ≤
      (μ {Y | directionRefresh a (X,Y) ∈ B} + μ {Y | directionRefresh a (X,Y) ∈ U}) + K) :
    μ (S ∩ A) ≤ (μ (S ∩ B) + μ U) + K * μ S := by
  let f (D : Set (BandMatrix W n)) X := μ {Y | directionRefresh a (X,Y) ∈ D}
  have hf (D) (hd : MeasurableSet D) : Measurable (f D) :=
    measurable_measure_prodMk_left (measurable_directionRefresh a hd)
  have he (D) (hd : MeasurableSet D) : μ D = ∫⁻ X, f D X ∂μ := by
    rw [← (directionRefresh_openMatrixLaw a).measure_preimage hd.nullMeasurableSet,
      Measure.prod_apply (measurable_directionRefresh a hd)]
    rfl
  rw [he _ (hS.inter hA),he _ (hS.inter hB),he _ hU,← lintegral_indicator_const hS,
    ← lintegral_add_right _ (hf U hU),
    ← lintegral_add_right _ (measurable_const.indicator hS)]
  apply lintegral_mono_ae
  filter_upwards [h] with X hx
  by_cases hs : X ∈ S
  · have hd (D) : f (S ∩ D) X = f D X := by
      unfold f
      congr 1
      ext Y
      exact and_iff_right (Eq.mpr (huse.refresh X Y) hs)
    rw [hd,hd,indicator_of_mem hs]
    exact hx
  · have hd : f (S ∩ A) X = 0 := by
      refine le_antisymm ((measure_mono (t:=∅) ?_).trans_eq measure_empty) zero_le
      rintro Y ⟨hy,_⟩
      exact hs (Eq.mp (huse.refresh X Y) hy)
    rw [hd]
    exact zero_le

theorem revisedCore_refresh_compare (hW : 4 ≤ W) (hw : ‖w‖^2 ≤ 1)
    (hN : 0 < N) (hc : 0 < c) (hc' : c ≤ 1) (ht : 0 ≤ t)
    (i : Site W n) (a k : Fin n)
    (D₀ D₁ : BandMatrix W n → BandMatrix W n)
    (hD₀ : Measurable D₀) (hD₁ : Measurable D₁)
    (h₀ : ∀ᵐ X ∂μ, (D₀ X).det ≠ 0)
    (h₁ : ∀ᵐ X ∂μ, (D₁ X).det ≠ 0)
    (hs : ∀ᵐ X ∂μ, DirectionSupported E a (D₁ X) ∧ (D₁ X)⁻¹ (a,i.2) i ≠ 0)
    (he₀ : ∀ X Y, D₀ (directionRefresh a (X,Y)) = revisedCoreChange a (D₁ X) 0 Y)
    (he₁ : ∀ X Y, D₁ (directionRefresh a (X,Y)) = revisedCoreChange a (D₁ X) w Y)
    (S U : Set (BandMatrix W n)) (hS : MeasurableSet S) (hU : MeasurableSet U)
    (huse : RevisedCoreUsesRows {a}ᶜ S)
    (hu : ∀ X, X ∉ U → a = i.1 ∨ directionEnergy w (revisedCoreInverseWindow i a (D₁ X)) ≤ 1-c) :
    μ (S ∩ D₀ ⁻¹' revisedCoreEndEvent i k t) ≤
      (μ (S ∩ D₁ ⁻¹' revisedCoreEndEvent i k (revisedCoreLoss N c*t)) + μ U) +
      (revisedCorePrice N + revisedCorePrice N) * μ S := by
  refine revisedCore_refresh_bound a S _ _ U hS
    (hD₀ (measurable_revisedCoreEndEvent _ _ _)) (hD₁ (measurable_revisedCoreEndEvent _ _ _))
    hU huse _ ?_
  have h := (directionRefresh_openMatrixLaw (W:=W) a).quasiMeasurePreserving
  filter_upwards [hs,h₁,Measure.ae_ae_of_ae_prod (h.ae h₀),
    Measure.ae_ae_of_ae_prod (h.ae h₁)] with X hs' hT hx hy
  simp only [mem_preimage,he₀,he₁] at hx hy ⊢
  refine revisedCore_column_compare hW hw hN hc hc' ht i a k _ hs'.1 hT hs'.2 hx hy _
    (Filter.Eventually.of_forall fun Y hY ↦ ?_)
  simpa only [he₁] using hu (directionRefresh a (X,Y)) hY

end NHBandPoisson
