module

public import NHBandPoisson.PoissonDirectionObservable

/-! A null-line density on a fixed exterior gives the conditional estimate (6.6).
The mixing measure absorbs the normalization and the cofactor vector. It need
not be a probability measure. Testing the equality on the constant one
determines the normalization. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n L : ℕ}


variable {a : Fin n} {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_directionObservable_comp {I : Type*} [Fintype I]
    (w : ℂ) (c : ℝ) {A : Ω → Matrix I (RevisedCoreIndex W a) ℂ}
    {u : Ω → DirectionWindow W a} (hA : Measurable A) (hu : Measurable u) :
    Measurable (fun x ↦ directionObservable w c (A x) (u x)) := by
  let G := fun p : Matrix I (RevisedCoreIndex W a) ℂ × DirectionWindow W a ↦
    directionObservable w c p.1 p.2
  have hG : Measurable G := measurable_directionObservable w c
  change Measurable (G ∘ (fun x ↦ (A x,u x)))
  exact hG.comp (hA.prodMk hu)

def DirectionLineLaw (μ : Measure Ω) (u : Ω → DirectionWindow W a) (w : ℂ) : Prop :=
  ∃ m : ℕ, W ≤ m+1+1 ∧
    ∃ (V : Matrix (RevisedCoreIndex W a) (Fin (m+1)) ℂ) (b : Fin (m+1) → ℝ)
      (ν : Measure (Fin (m+1) → ℂ)),
    Vᴴ * V = 1 ∧ (∀ j, 0 ≤ b j) ∧
    (∀ v, directionAverage b v ≤ directionEnergy w (WithLp.toLp 2 (V *ᵥ v))) ∧
    ∀ f : DirectionWindow W a → ℝ≥0∞, Measurable f → DirectionInvariant f →
      (∫⁻ x, f (u x) ∂μ) =
        ∫⁻ d, ∫⁻ v, directionDensity W b d v * f (WithLp.toLp 2 (V *ᵥ v))
          ∂directionGaussian (Fin (m+1)) ∂ν

set_option maxHeartbeats 900000 in
theorem DirectionLineLaw.bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : Ω → DirectionWindow W a} {w : ℂ} (h : DirectionLineLaw μ u w)
    {I : Type*} [Fintype I] (A : Matrix I (RevisedCoreIndex W a) ℂ)
    {c : ℝ} (hc : 0<c) (hc' : c≤1) :
    (∫⁻ x, directionObservable w c A (u x) ∂μ) ≤ ENNReal.ofReal (3 * directionBound c) := by
  obtain ⟨m,hw,V,b,ν,hV,hb,hE,h⟩ := h
  have hn := h (fun _ ↦ 1) measurable_const (fun _ _ _ ↦ rfl)
  simp only [lintegral_const,measure_univ,mul_one] at hn
  have hm : Measurable (directionObservable w c A) :=
    measurable_directionObservable_comp w c (A:=fun _ : DirectionWindow W a ↦ A)
      (u:=id) measurable_const measurable_id
  rw [h _ hm (directionObservable_invariant w c A)]
  calc
    _ ≤ ∫⁻ d, ENNReal.ofReal (3 * directionBound c) *
        (∫⁻ v, directionDensity W b d v ∂directionGaussian (Fin (m+1))) ∂ν := by
      apply lintegral_mono
      intro d
      refine le_trans ?_ (direction_frame_integral A V hV hc hc' b hb d (by simpa using hw))
      apply lintegral_mono
      intro v
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      unfold directionObservable
      split
      next he => simp [(hE v).trans he]
      next => exact bot_le
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← hn,mul_one]

def DirectionLinesOn (μ : Measure (BandMatrix W L)) (e : Site W n ↪ Site W L)
    (w : ℂ) : Prop :=
  ∀ (i : Site W n) (a : Fin n), 0 < a.val → a.val+1 < n →
    ∀ᵐ X ∂μ, DirectionLineLaw μ
      (fun Y ↦ directionColumn e i a w (directionRefresh (e (a,i.2)).1 (X,Y))) w

def DirectionRegularOn (μ : Measure (BandMatrix W L)) (e : Site W n ↪ Site W L)
    (w : ℂ) (c B : ℝ) : Prop :=
  ∀ (i : Site W n) (a : Fin n), 0 < a.val → a.val+1 < n →
    μ {X | 1-c < directionEnergy w (directionColumn e i a w X)} ≤
      ENNReal.ofReal (B/(W:ℝ)^3)

set_option maxHeartbeats 900000 in
theorem DirectionLinesOn.integral {μ : Measure (BandMatrix W L)} [IsProbabilityMeasure μ]
    {e : Site W n ↪ Site W L} {w : ℂ} (h : DirectionLinesOn μ e w)
    (hr : ∀ r : Fin L, MeasurePreserving (directionRefresh r) (μ.prod μ) μ)
    {c : ℝ} (hc : 0<c) (hc' : c≤1) (i : Site W n) (k : Fin n)
    (ha : 0 < a.val) (ha' : a.val+1 < n)
    (A : BandMatrix W L → RevisedCoreMap W a k) (hm : Measurable A)
    (hA : RevisedCoreUsesRows {(e (a,i.2)).1}ᶜ A) :
    (∫⁻ X, directionObservable w c (A X) (directionColumn e i a w X) ∂μ) ≤
      ENNReal.ofReal (3 * directionBound c) := by
  let r := (e (a,i.2)).1
  let F X := directionObservable w c (A X) (directionColumn e i a w X)
  have hF : Measurable F := measurable_directionObservable_comp w c hm
    (measurable_directionColumn e i a w)
  rw [← (hr r).lintegral_comp hF,lintegral_prod (fun p ↦ F (directionRefresh r p))
    (hF.comp (hr r).measurable).aemeasurable]
  refine le_trans (b := ∫⁻ _ : BandMatrix W L, ENNReal.ofReal (3 * directionBound c) ∂μ)
    (lintegral_mono_ae ?_) (by simp)
  filter_upwards [h i a ha ha'] with X hX
  simp only [F,r,hA.refresh]
  exact hX.bound (A X) hc hc'

end NHBandPoisson

