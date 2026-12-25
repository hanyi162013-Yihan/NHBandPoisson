module

public import NHBandPoisson.CrossoverArcPrincipalShortArcMoment

/-! Relative rank-one responses at the microscopic center. Any reference
arc of positive length calibrates the signed response simultaneously at
all nonzero sources and for all uniformly bounded spatial pins. -/

@[expose] public noncomputable section

open Filter
open scoped Topology NNReal

namespace NHBandPoisson

theorem tendsto_crossoverArcPrincipalIntervalMoment_ratio
    {τ : ℝ} (hτ : 0 < τ) (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (hk : Tendsto k atTop atTop) (hLen : ∀ n, 3 ≤ l n + 1)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / (k n + 1)) atTop (𝓝 τ))
    {w w₀ : ℂ} (hw : w ≠ 0) (hw₀ : w₀ ≠ 0) (d d₀ : unitInterval)
    (hd₀ : 0 < (d₀ : ℝ)) (a a₀ : ∀ n, Fin (l n + 1) → ℂ) {B B₀ : ℝ}
    (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀) (ha : ∀ n i, ‖a n i‖ ≤ B)
    (ha₀ : ∀ n i, ‖a₀ n i‖ ≤ B₀) :
    let S : ℝ≥0 := ⟨3 * τ / 2, by positivity⟩
    let M (z : ℂ) (s : unitInterval) :=
      crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S s (‖z‖ ^ 2)
    (∀ᶠ n in atTop, crossoverArcPrincipalIntervalMoment (k n) w₀ d₀ (a₀ n) ≠ 0) ∧
      Tendsto (fun n ↦ crossoverArcPrincipalIntervalMoment (k n) w d (a n) /
        crossoverArcPrincipalIntervalMoment (k n) w₀ d₀ (a₀ n))
        atTop (𝓝 ((M w d / M w₀ d₀ : ℝ) : ℂ)) := by
  intro S M
  have hS : 0 < S := by change 0 < 3 * τ / 2; positivity
  have ht : 0 < S⁻¹ := inv_pos.mpr hS
  have hM : 0 < M w₀ d₀ := (crossoverArcShortArcSecondMoment_bounds
    (continuous_crossoverArcCircleHeatValue ht) (crossoverArcCircleHeatValue_nonneg _)
    (crossoverArcCircleHeatValue_periodic _) (integral_crossoverArcCircleHeatValue ht)
    hd₀ d₀.property.2 S.coe_nonneg (sq_nonneg ‖w₀‖)).1
  obtain ⟨c,hc,H⟩ := exists_tendsto_crossoverArcPrincipalIntervalMoment_shortArc_allMarks
    hτ l k hl hk hLen hRatio
  have hRef := H hw₀ d₀ a₀ hB₀ ha₀
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hRefNZ : (c : ℂ) * (M w₀ d₀ : ℂ) ≠ 0 :=
    mul_ne_zero hc' (by exact_mod_cast hM.ne')
  refine ⟨hRef.eventually_ne hRefNZ, ?_⟩
  have h := (H hw d a hB ha).div hRef hRefNZ
  change Tendsto _ atTop (𝓝 (((c : ℂ) * (M w d : ℂ)) / ((c : ℂ) * (M w₀ d₀ : ℂ)))) at h
  rwa [mul_div_mul_left _ _ hc', ← Complex.ofReal_div] at h

end NHBandPoisson
