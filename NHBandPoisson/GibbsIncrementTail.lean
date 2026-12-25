module

public import NHBandPoisson.CumulativeIncrements
public import NHBandPoisson.GibbsScoreTail

/-! Control the size of increments using the optimized centered-score tail. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal

namespace NHBandPoisson

/-- The deterministic score bound for an arbitrary zero-sum increment vector. -/
theorem ring_increment_abs_le_of_centeredScore {q δ t : ℝ} (hδ : 0 < δ) (hq : 0 ≤ q)
    (hbulk : q ≤ 1 - δ) (ht : 2 * t ≤ 1 / 4) {ℓ : ℕ} (y : RingIncrements ℓ)
    (hy : ∀ i, |centeredPeriodicScore q y i| ≤ t) :
    ∀ i, |y.val i| ≤ 1000 * t / δ := by
  obtain ⟨x, hx⟩ := logMassIncrements_surjective_on_ring y
  have h : ∀ i, |periodicScore q (logMassIncrements x) i -
      (∑ j, periodicScore q y.val j) / (ℓ : ℝ)| ≤ t := by
    intro i
    rw [hx]
    exact hy i
  have hh := periodicScore_abs_le_twice_centered q x h
  rw [hx] at hh
  intro i
  have hi := periodic_increment_le_of_scores hδ hq hbulk ht y.val hh i
  convert hi using 1
  ring

/-- The large-increment probability bound for the reference Gibbs weight. -/
theorem gibbs_increment_maxTail_le {q δ W L : ℝ} (hδ : 0 < δ) (hq : 0 ≤ q)
    (hbulk : q ≤ 1 - δ) (hW : 0 < W) (hL : 0 ≤ L) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (μ : Measure (RingIncrements ℓ)) [IsAddRightInvariant μ]
    {H : RingIncrements ℓ → ℝ} (hH : Measurable H)
    (hLip : ∀ y z, H y - H z ≤ L * ∑ i, |y.val i - z.val i|)
    {u : ℝ} (hu : 0 ≤ u) (hsmall : 2 * (2 * L / W + Real.sqrt (28 * u / W)) ≤ 1 / 4) :
    (∫⁻ y in {y : RingIncrements ℓ | ∃ i,
      1000 * (2 * L / W + Real.sqrt (28 * u / W)) / δ < |y.val i|},
      gibbsWeight q W H y ∂μ) ≤
      (ℓ : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-u)) * ∫⁻ y, gibbsWeight q W H y ∂μ := by
  let t := 2 * L / W + Real.sqrt (28 * u / W)
  have ht := gibbs_centeredScore_maxTail_le hq (by linarith) hW hL hℓ μ hH hLip hu
  refine le_trans (lintegral_mono_set ?_) ht
  rintro y ⟨i, hi⟩
  by_contra hn
  have hy (j : Fin ℓ) : |centeredPeriodicScore q y j| ≤ t :=
    le_of_not_gt (fun hj ↦ hn ⟨j, hj⟩)
  exact (not_lt_of_ge (ring_increment_abs_le_of_centeredScore hδ hq hbulk hsmall y hy i)) hi

end NHBandPoisson
