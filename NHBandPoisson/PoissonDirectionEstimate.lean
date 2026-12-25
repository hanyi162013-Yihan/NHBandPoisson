module

public import NHBandPoisson.PoissonDirectionLine
public import NHBandPoisson.RevisedCorePropagation

/-! Section 6.2, Step 1. Equation (6.5) pays for the exceptional samples.
The line law on the refreshed rows controls the complementary integral
uniformly in the exterior operator, yielding the input of Step 3. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n L : ℕ}


theorem DirectionLinesOn.clipped {μ : Measure (BandMatrix W L)} [IsProbabilityMeasure μ]
    {e : Site W n ↪ Site W L} {w : ℂ} (h : DirectionLinesOn μ e w)
    (hr : ∀ r : Fin L, MeasurePreserving (directionRefresh r) (μ.prod μ) μ)
    {c B : ℝ} (hc : 0<c) (hc' : c≤1) (hreg : DirectionRegularOn μ e w c B) :
    RevisedCoreDirectionOn μ e w (max B (3 * directionBound c)) := by
  intro i a k ha ha' A hm hA
  let u := directionColumn e i a w
  let S := {X | 1-c < directionEnergy w (u X)}
  refine ⟨S,(hreg i a ha ha').trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))),?_⟩
  have he : Sᶜ.indicator (fun X ↦ ENNReal.ofReal (revisedCoreDirection W (A X) (u X))) =
      fun X ↦ directionObservable w c (A X) (u X) := by
    funext X
    by_cases hX : 1-c < directionEnergy w (u X)
    · have hS : X ∉ Sᶜ := fun hn ↦ hn hX
      simp [indicator_of_notMem hS,directionObservable,not_le.mpr hX]
    · have hS : X ∈ Sᶜ := hX
      simp [indicator_of_mem hS,directionObservable,le_of_not_gt hX]
  let g X := ENNReal.ofReal (revisedCoreDirection W (A X) (u X))
  change AEMeasurable (Sᶜ.indicator g) μ ∧ (∫⁻ t,Sᶜ.indicator g t ∂μ) ≤ _
  unfold g
  rw [he]
  refine ⟨(measurable_directionObservable_comp w c hm
    (measurable_directionColumn e i a w)).aemeasurable,?_⟩
  exact (h.integral hr hc hc' i k ha ha' A hm hA).trans
    (ENNReal.ofReal_le_ofReal (le_max_right _ _))

def DirectionProjectiveLaws : Prop :=
  ∀ W n : ℕ, 1 ≤ W → W ≤ n → ∀ w : ℂ,
    DirectionLinesOn (openMatrixLaw W n) (Function.Embedding.refl _) w ∧
    ∀ L s : ℕ, ∀ h : s+n ≤ L,
      DirectionLinesOn (matrixLaw W L) (boxIntervalSiteEmbedding W s h) w

def DirectionRegularity : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c > 0, c ≤ 1 ∧ ∃ B ≥ 0, ∃ M : ℕ,
    ∀ W n : ℕ, M ≤ W → 1 ≤ W → W ≤ n → n ≤ W^2 → ∀ w ∈ bulk δ,
      DirectionRegularOn (openMatrixLaw W n) (Function.Embedding.refl _) w c B ∧
      ∀ L s : ℕ, ∀ h : s+n ≤ L, L ≤ W^2 →
        DirectionRegularOn (matrixLaw W L) (boxIntervalSiteEmbedding W s h) w c B

theorem revisedCoreDirection_of_projective (hp : DirectionProjectiveLaws)
    (hr : DirectionRegularity) : RevisedCoreDirectionEstimate := by
  intro δ hδ hδ'
  obtain ⟨c,hc,hc',B,hB,M,h⟩ := hr δ hδ hδ'
  refine ⟨max B (3 * directionBound c),le_max_of_le_left hB,M,?_⟩
  intro W n hM hW hn hn' w hw
  obtain ⟨ho,hr⟩ := h W n hM hW hn hn' w hw
  obtain ⟨hlo,hlr⟩ := hp W n hW hn w
  exact ⟨hlo.clipped directionRefresh_openMatrixLaw hc hc' ho,
    fun L s he hL ↦ (hlr L s he).clipped directionRefresh_matrixLaw hc hc' (hr L s he hL)⟩

end NHBandPoisson

