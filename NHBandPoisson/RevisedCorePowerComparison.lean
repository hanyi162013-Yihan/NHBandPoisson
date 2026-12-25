module

public import NHBandPoisson.RevisedCorePowerGap

/-! Section 6.2, equation (6.4), for both ambient graphs and every
nonwrapping interval. The exponential coefficient is independent of
the requested polynomial accuracy. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W L n s : ℕ}

theorem revisedCore_power_comparison :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ C ≥ 0, ∀ K : ℕ, ∃ B ≥ 0,
    ∀ W L r n s : ℕ, 1 ≤ W → L ≤ W^2 → W ≤ r → ∀ h : s+n ≤ L,
    ∀ i : Site W n, 3*r ≤ i.1.val → i.1.val+3*r < n → ∀ w ∈ bulk δ,
    let e := boxIntervalSiteEmbedding W s h
    let R := C * Real.exp (-d*(r:ℝ)/W) + B/(W:ℝ)^K
    (∫⁻ X, ENNReal.ofReal (revisedCoreWindowGap e i w X
      ((cutPeriodicWrap X).submatrix e e)) ∂matrixLaw W L) ≤ ENNReal.ofReal R ∧
    (∫⁻ Y, ENNReal.ofReal (revisedCoreWindowGap e i w Y
      (Y.submatrix e e)) ∂openMatrixLaw W L) ≤ ENNReal.ofReal R := by
  intro δ hδ hδ'
  obtain ⟨d,hd,C,hC,h⟩ := revisedCore_power_ring_interval δ hδ hδ'
  refine ⟨d,hd,2*C,by positivity,?_⟩
  intro K
  obtain ⟨B,hB,hK⟩ := h K
  refine ⟨2*B,by positivity,?_⟩
  intro W L r n s hW hL hr hs i hi hi' w hw e R
  let D := C * Real.exp (-d*(r:ℝ)/W) + B/(W:ℝ)^K
  have hD : 0 ≤ D := by unfold D; positivity
  have he : ENNReal.ofReal R = ENNReal.ofReal D + ENNReal.ofReal D := by
    rw [← ENNReal.ofReal_add hD hD]
    unfold R D
    congr 1
    ring
  have h₀ := hK W L r n s hW hL hr hs i hi hi' w hw
  have hx : (e i).1.val = s+i.1.val := rfl
  have h₁ := hK W L r L 0 hW hL hr (by omega) (e i) (by omega) (by omega) w hw
  dsimp only at h₁
  rw [revisedCore_full_embedding] at h₁
  rw [he]
  exact ⟨le_add_right h₀,(revisedCoreWindowGap_open hs i w).trans (add_le_add h₁ h₀)⟩

theorem revisedCoreWindowGap_mean (hW : 1 ≤ W) (μ : Measure (BandMatrix W L))
    (e : Site W n ↪ Site W L) (i : Site W n) (w : ℂ)
    {Q : BandMatrix W L → BandMatrix W n} (hq : Measurable Q) {R : ℝ} (hR : 0 ≤ R)
    (h : (∫⁻ X, ENNReal.ofReal (revisedCoreWindowGap e i w X (Q X)) ∂μ) ≤ ENNReal.ofReal R) :
    let F X := ‖revisedCoreWindow i.1
      (revisedCoreColumn X w (e i) ∘ e - revisedCoreColumn (Q X) w i)‖
    Integrable F μ ∧ (∫ X, F X ∂μ) / Real.sqrt W ≤ R := by
  intro F
  let G X := revisedCoreWindowGap e i w X (Q X)
  have hm : Measurable G := measurable_revisedCoreWindowGap e i w hq
  have hn : ∀ᵐ X ∂μ, 0 ≤ G X := ae_of_all _ fun _ ↦ div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hi : Integrable G μ :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr
      (h.trans_lt ENNReal.ofReal_lt_top)⟩
  have hf : F = fun X ↦ G X * Real.sqrt W := by
    funext X
    exact (div_mul_cancel₀ (F X) (by positivity : Real.sqrt (W:ℝ) ≠ 0)).symm
  refine ⟨hf.symm ▸ hi.mul_const _,?_⟩
  rw [← integral_div]
  change (∫ X, G X ∂μ) ≤ R
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hR)

/-- Equation (6.4). For every source at least 3r blocks from both ends
of the chosen interval, compare its actual resolvent column on the
three neighboring blocks with the restricted resolvent column. Both
untruncated norms are integrable. The first estimate is periodic and
the second is for the ordinary path. -/
theorem revisedCore_equation_6_4 :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ C ≥ 0, ∀ K : ℕ, ∃ B ≥ 0,
    ∀ W L r n s : ℕ, 1 ≤ W → L ≤ W^2 → W ≤ r → ∀ h : s+n ≤ L,
    ∀ i : Site W n, 3*r ≤ i.1.val → i.1.val+3*r < n → ∀ w ∈ bulk δ,
    let e := boxIntervalSiteEmbedding W s h
    let F (X : BandMatrix W L) (Q : BandMatrix W n) :=
      ‖revisedCoreWindow i.1 (revisedCoreColumn X w (e i) ∘ e - revisedCoreColumn Q w i)‖
    let Fper X := F X ((cutPeriodicWrap X).submatrix e e)
    let Fop X := F X (X.submatrix e e)
    let R := C * Real.exp (-d*(r:ℝ)/W) + B/(W:ℝ)^K
    (Integrable Fper (matrixLaw W L) ∧ (∫ X, Fper X ∂matrixLaw W L) / Real.sqrt W ≤ R) ∧
    (Integrable Fop (openMatrixLaw W L) ∧ (∫ X, Fop X ∂openMatrixLaw W L) / Real.sqrt W ≤ R) := by
  intro δ hδ hδ'
  obtain ⟨d,hd,C,hC,h⟩ := revisedCore_power_comparison δ hδ hδ'
  refine ⟨d,hd,C,hC,?_⟩
  intro K
  obtain ⟨B,hB,hK⟩ := h K
  refine ⟨B,hB,?_⟩
  intro W L r n s hW hL hr hs i hi hi' w hw e F Fper Fop R
  obtain ⟨hper,hop⟩ := hK W L r n s hW hL hr hs i hi hi' w hw
  have hR : 0 ≤ R := by unfold R; positivity
  exact ⟨revisedCoreWindowGap_mean hW _ e i w
      ((continuous_cutPeriodicWrap W L).matrix_submatrix e e).measurable hR hper,
    revisedCoreWindowGap_mean hW _ e i w
      (continuous_id.matrix_submatrix e e).measurable hR hop⟩

end NHBandPoisson
