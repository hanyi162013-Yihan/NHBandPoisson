module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Real

/-! If a random finite measure is a single Dirac mass on a good
event, its mean differs from the corresponding conditional readout
only by the masses contributed by the exceptional events. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem abs_real_bind_sub_restrict_map_le_of_singleton
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] (μ : Measure Ω) [IsFiniteMeasure μ]
    {K : Ω → Measure Y} (hK : Measurable K) [IsFiniteMeasure (μ.bind K)]
    {H : Ω → Y} (hH : Measurable H) {G D : Set Ω} (hG : MeasurableSet G) (hGD : G ⊆ D)
    (hDirac : ∀ᵐ p ∂μ, p ∈ G → K p = Measure.dirac (H p)) (B : Set Y) :
    |(μ.bind K).real B-((μ.restrict D).map H).real B| ≤
      ((μ.bind K).real univ-μ.real G)+(((μ.restrict D).map H).real univ-μ.real G) := by
  let K₀ := (μ.restrict G).map H
  let K₁ := (μ.restrict Gᶜ).bind K
  let K₂ := ((μ.restrict D).restrict Gᶜ).map H
  let L := (μ.restrict D).map H
  have hDir : (μ.restrict G).bind K = K₀ := by
    rw [Measure.bind_congr_right ((ae_restrict_iff' hG).mpr hDirac)]
    exact Measure.bind_dirac_eq_map _ hH
  have hA : μ.bind K = K₀+K₁ := by
    rw [← hDir]
    ext S hS
    change (μ.bind K) S = (((μ.restrict G).bind K) + (μ.restrict Gᶜ).bind K) S
    rw [Measure.bind_apply hS hK.aemeasurable,Measure.add_apply,
      Measure.bind_apply hS hK.aemeasurable,Measure.bind_apply hS hK.aemeasurable,
      ← lintegral_add_measure,Measure.restrict_add_restrict_compl hG]
  have hDG : (μ.restrict D).restrict G = μ.restrict G := by
    rw [Measure.restrict_restrict hG,inter_eq_left.mpr hGD]
  have hL : L = K₀+K₂ := by
    change (μ.restrict D).map H = _
    calc
      _ = (((μ.restrict D).restrict G) + ((μ.restrict D).restrict Gᶜ)).map H := by
        rw [Measure.restrict_add_restrict_compl hG]
      _ = _ := by rw [Measure.map_add _ _ hH,hDG]
  have : IsFiniteMeasure K₀ := by unfold K₀; infer_instance
  have : IsFiniteMeasure K₁ := ⟨by
    refine lt_of_le_of_lt (show K₁ univ ≤ (μ.bind K) univ by
      rw [hA,Measure.add_apply]
      exact le_add_of_nonneg_left (show 0 ≤ K₀ univ from zero_le)) (measure_lt_top _ _)⟩
  have : IsFiniteMeasure K₂ := by unfold K₂; infer_instance
  have hMass : K₀.real univ = μ.real G := by
    change ((μ.restrict G).map H).real univ = μ.real G
    rw [measureReal_def,Measure.map_apply hH MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
    rfl
  have hRA (S : Set Y) : (μ.bind K).real S = K₀.real S+K₁.real S := by
    simp only [measureReal_def,hA,Measure.add_apply,
      ENNReal.toReal_add (measure_ne_top K₀ S) (measure_ne_top K₁ S)]
  have hRL (S : Set Y) : L.real S = K₀.real S+K₂.real S := by
    simp only [measureReal_def,hL,Measure.add_apply,
      ENNReal.toReal_add (measure_ne_top K₀ S) (measure_ne_top K₂ S)]
  change |(μ.bind K).real B-L.real B| ≤ ((μ.bind K).real univ-μ.real G) + (L.real univ-μ.real G)
  rw [hRA B,hRL B,hRA univ,hRL univ,hMass]
  have hOne : K₁.real B ≤ K₁.real univ := measureReal_mono (subset_univ _)
  have hTwo : K₂.real B ≤ K₂.real univ := measureReal_mono (subset_univ _)
  exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := K₁) (s := B),measureReal_nonneg (μ := K₁) (s := univ)],
    by linarith [measureReal_nonneg (μ := K₂) (s := B),measureReal_nonneg (μ := K₂) (s := univ)]⟩

end NHBandPoisson
