module

public import NHBandPoisson.RevisedCoreProjectiveCost

/-! Compare a ratio of two projected masses before and after including
the deterministic shift in one set of Gaussian rows. Either the ratio
is small in the centered law or it is large in the shifted law off a
small event. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set Filter
open scoped ENNReal

namespace NHBandPoisson

universe u

variable {m W N : ℕ} {I J : Type u} {Ω : Type*} [Fintype I] [Fintype J] {p : Fin m}
    [MeasurableSpace Ω] {μ : Measure Ω}

theorem revisedCore_zero_spectrum (W : ℕ) (p : Fin m) :
    DirectionSpectrum W (0 : DirectionArray p) 0 := by
  intro v
  simp [directionTotal]

theorem revisedCoreNull_preserving {Z : Ω → DirectionArray p}
    (hZ : MeasurePreserving Z μ (directionArrayLaw p)) (M : DirectionArray p)
    {S : Set (Fin m → ℂ)} (hS : MeasurableSet S) :
    μ {x | directionNull (Z x+M) ∈ S} =
      directionArrayLaw p {T | directionNull (T+M) ∈ S} := by
  have hm : Measurable (fun T ↦ directionNull (T+M)) :=
    (measurable_directionNull _).comp (continuous_id.add continuous_const).measurable
  exact hZ.measure_preimage (hm hS).nullMeasurableSet

theorem revisedCore_projective_compare (hW : 0 < W) (hm : 4 ≤ m)
    (hw : W ≤ m+1) (hm' : m ≤ 2*W) (hN : 0 < N)
    {c t : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (ht : 0 ≤ t)
    {Z : Ω → DirectionArray p} (hZ : MeasurePreserving Z μ (directionArrayLaw p))
    {M : DirectionArray p} {b : Fin m → ℝ} (hs : DirectionSpectrum W M b)
    (hb : ∀ i, b i ∈ Icc (0:ℝ) 3)
    (A : Matrix I (Fin m) ℂ) (B : Matrix J (Fin m) ℂ)
    (E₀ E₁ U : Set Ω)
    (h₀ : ∀ᵐ x ∂μ, x ∈ E₀ → directionNull (Z x) ∈ revisedCoreRatioTest A B t)
    (h₁ : ∀ᵐ x ∂μ, directionNull (Z x+M) ∈
        revisedCoreRatioTest A B (revisedCoreLoss N c*t) → x ∈ E₁)
    (hu : ∀ᵐ x ∂μ, x ∉ U → let v := directionNull (Z x+M)
      directionAverage b v ≤ 1-c ∨ W * directionTotal (B *ᵥ v) ≤
        revisedCoreHigh N c * matrixSquareMass B * directionTotal v) :
    μ E₀ ≤ (μ E₁ + μ U) + (revisedCorePrice N + revisedCorePrice N) := by
  have hw' : W ≤ 2*m := by omega
  let L := revisedCoreLow N
  let H := revisedCoreHigh N c
  have hH : 0 < H := lt_of_lt_of_le (by norm_num) (revisedCoreHigh_ge hN hc hc')
  have hₛ (T : DirectionArray p) (q : Fin m → ℝ)
      (h : DirectionSpectrum W T q) (hq : ∀ i, q i ∈ Icc (0:ℝ) 3)
      {K : Type u} [Fintype K] (D : Matrix K (Fin m) ℂ) :
      μ {x | directionNull (Z x+T) ∈ revisedCoreSmallImage N D} ≤ revisedCorePrice N := by
    rw [revisedCoreNull_preserving hZ _ (measurable_revisedCoreSmallImage _ _)]
    exact h.revisedCore_price_small hm hw' hN hq D
  have hₗ (T : DirectionArray p) (q : Fin m → ℝ)
      (h : DirectionSpectrum W T q) (hq : ∀ i, q i ∈ Icc (0:ℝ) 3)
      {K : Type u} [Fintype K] (D : Matrix K (Fin m) ℂ) :
      μ {x | directionNull (Z x+T) ∈ revisedCoreLargeImage W c H q D} ≤ revisedCorePrice N := by
    rw [revisedCoreNull_preserving hZ _ (measurable_revisedCoreLargeImage _ _ _ _ _)]
    exact h.revisedCore_price_large hw hN (fun i ↦ (hq i).1) D hc hc'
  rcases le_or_gt (H*matrixSquareMass A) (t*(L*matrixSquareMass B)) with h|h
  · have hq (i : Fin m) : (0 : Fin m → ℝ) i ∈ Icc (0:ℝ) 3 := by simp
    have hS := hₛ _ _ (revisedCore_zero_spectrum W p) hq B
    have hT := hₗ _ _ (revisedCore_zero_spectrum W p) hq A
    refine le_trans ?_ (le_add_left (add_le_add hS hT))
    refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
    filter_upwards [h₀] with x hx
    intro he
    simp only [mem_union,mem_ofPred_eq,add_zero]
    by_contra! hn
    exact revisedCoreRatioTest_low hW hm' A B hc' ht h _ (hx he) hn.1 hn.2
  · have hS := hₛ _ _ hs hb A
    have hT := hₗ _ _ hs hb B
    refine le_trans ?_ (add_le_add (measure_union_le E₁ U) (add_le_add hS hT))
    refine le_trans ?_ ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
    apply measure_mono_ae
    filter_upwards [h₁,hu] with x hx hu'
    intro _
    by_contra! hn
    have he : x ∉ E₁ ∧ x ∉ U ∧ directionNull (Z x+M) ∉ revisedCoreSmallImage N A ∧
        directionNull (Z x+M) ∉ revisedCoreLargeImage W c H b B := by
      simpa only [mem_union,mem_ofPred_eq,not_or,and_assoc] using hn
    obtain ⟨h₁',hU,hA,hB⟩ := he
    have hh : W * directionTotal (B *ᵥ directionNull (Z x+M)) ≤
        H * matrixSquareMass B * directionTotal (directionNull (Z x+M)) := by
      rcases hu' hU with hgood|hgood
      · exact le_of_not_gt fun h' ↦ hB ⟨hgood,h'⟩
      · exact hgood
    exact h₁' (hx (revisedCoreRatioTest_high hW hm' A B ht (revisedCoreLow_pos hN)
      hH h _ (directionTotal_pos_point _) hA hh))

end NHBandPoisson
