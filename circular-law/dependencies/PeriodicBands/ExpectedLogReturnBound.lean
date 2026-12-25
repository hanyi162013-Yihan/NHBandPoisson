module

public import PeriodicBands.SpectralLogSquareBudget
public import PeriodicBands.EmpiricalNegativeLog
public import PeriodicBands.LogCutoffFailureBudget

/-! # Quantitative C.11 for a finite probability-times-area measure -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem expected_negative_log_return_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {M : ℕ} (hM : 1 ≤ M)
    (a d : ℕ) (s : Ω → ℕ → ℝ) (hs : ∀ j < M, Measurable (fun x => s x j))
    (H : Ω → ℝ) (hH2 : Integrable (fun x => H x ^ 2) μ)
    {E : Set Ω} (hE : MeasurableSet E) {K p Q T : ℝ}
    (hK : 1 ≤ K) (hT : 0 < T) (hp : μ.real E ≤ p)
    (hf2 : Integrable (fun x => empiricalNegativeLog M (s x) ^ 2) μ)
    (hQ : (∫ x, empiricalNegativeLog M (s x) ^ 2 ∂μ) ≤ Q)
    (hH : ∀ x ∉ E, 1 ≤ H x)
    (hLeast : ∀ x ∉ E, ∀ j < M, 1 / (M : ℝ) ^ a ≤ s x j)
    (hQuant : ∀ x ∉ E, ∀ j < M, Real.sqrt M ≤ (j : ℝ) →
      (1 / (K * H x ^ d)) * ((j : ℝ) / M) ^ d ≤ s x j) :
    (∫ x, empiricalNegativeLogTail M (Real.exp (-T)) (s x) ∂μ) ≤
      Real.sqrt (p * Q) +
        ((32 * (a : ℝ) ^ 2 + 3 * Real.log K ^ 2 + 96 * (d : ℝ) ^ 2) * μ.real Set.univ +
          3 * (d : ℝ) ^ 2 * (∫ x, H x ^ 2 ∂μ)) / T := by
  apply log_cutoff_integral_failure_budget μ
    (empiricalNegativeLog_measurable M s hs).aestronglyMeasurable
    (empiricalNegativeLogTail_measurable M _ s hs).aestronglyMeasurable
    (fun x => empiricalNegativeLog_nonneg M (s x))
    (fun x => empiricalNegativeLogTail_nonneg M _ (s x))
    (fun x => empiricalNegativeLogTail_le M _ (s x)) hf2 hH2 hE hp hQ
    (by positivity) (by positivity) hT
  intro x hx
  have hPos : ∀ j < M, 0 < s x j := by
    intro j hj
    exact (by positivity : 0 < 1 / (M : ℝ) ^ a).trans_le (hLeast x hx j hj)
  have hCut := empiricalNegativeLogTail_exp_square_bound hT (s x) hPos
  have hBudget := spectral_mean_negative_log_square_bound hM a d (s x) hK
    (hH x hx) (hLeast x hx) (hQuant x hx)
  exact hCut.trans (by dsimp only [empiricalNegativeLogSquare]; nlinarith)

end PeriodicBands
