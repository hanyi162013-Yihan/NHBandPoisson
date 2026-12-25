module

public import NHBandPoisson.PathGibbsScore

/-! Concentration of path log-mass increments around a finite boundary layer. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace NHBandPoisson

/-- The Gibbs score estimate and the deterministic path barrier give an
exponential tail for violations of the bound at any bond. -/
theorem openPathGibbs_boundaryTail_le {n : ℕ} {q : Fin (n+1) → ℝ}
    {δ t W L : ℝ} (hδ : 0 < δ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1-δ)
    (hq₀ : ∀ b, 0 ≤ q b) (hq₁ : ∀ b, q b ≤ 1)
    (hqi : ∀ b, b ≠ Fin.last n → q b = t) (hW : 0 < W)
    (μ : Measure (Fin n → ℝ)) [IsAddRightInvariant μ]
    {H : (Fin n → ℝ) → ℝ} (hH : Measurable H)
    (hLip : ∀ i x a, H x - H (openPathCoordinateShift x i a) ≤ L * |a|)
    {u : ℝ} (hu : 0 ≤ u)
    (hg₀ : 0 ≤ L/W + Real.sqrt (44*u/W)) (hg₁ : L/W + Real.sqrt (44*u/W) ≤ 1/4) :
    (∫⁻ x in {x | ∃ i : Fin n,
        max ((1000/δ)*(L/W + Real.sqrt (44*u/W)))
          (Real.log 20 * (14/(14+δ/1000))^pathBondDepth i) < |x i|},
      openPathGibbsWeight q W H x ∂μ) ≤
        n * ENNReal.ofReal (2 * Real.exp (-u)) * ∫⁻ x, openPathGibbsWeight q W H x ∂μ := by
  apply le_trans (lintegral_mono_set ?_) (openPathGibbs_anyTail_le hq₀ hq₁ hW μ hH hLip hu)
  intro x hx
  change ∃ i, L/W + Real.sqrt (44*u/W) < |openPathEdgeScore q x i|
  by_contra! hs
  obtain ⟨i, hi⟩ := hx
  exact (not_lt_of_ge (openPath_increment_le_of_scores q x hδ ht₀ ht₁
    hq₀ hq₁ hqi hg₀ hg₁ hs i)) hi

end NHBandPoisson
