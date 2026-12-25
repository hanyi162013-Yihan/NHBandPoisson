module

public import NHBandPoisson.WeakLimitShrinkingBall

/-! A moving lower-tail probability tends to zero when every
subsequence has a weak limit above the endpoint. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_measureReal_Iic_of_subseq_weakLimits_Iic_eq_zero
    (P : ℕ → ProbabilityMeasure ℝ) (c : ℝ) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hr' : ∀ n, 0 ≤ r n)
    (hP : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ Q : ProbabilityMeasure ℝ,
        Tendsto (P ∘ ψ ∘ φ) atTop (𝓝 Q) ∧ (Q : Measure ℝ) (Iic c) = 0) :
    Tendsto (fun n ↦ (P n : Measure ℝ).real (Iic (c + r n))) atTop (𝓝 0) := by
  let H (x : ℝ) := max 0 (x - c)
  have hH : Continuous H := continuous_const.max (continuous_id.sub continuous_const)
  let S (n : ℕ) := (P n).map H
  have he : H ⁻¹' ({0} : Set ℝ) = Iic c := by
    ext x
    change max 0 (x - c) = 0 ↔ x ≤ c
    rw [max_eq_left_iff, sub_nonpos]
  have hS (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ Q : ProbabilityMeasure ℝ,
        Tendsto (S ∘ ψ ∘ φ) atTop (𝓝 Q) ∧ (Q : Measure ℝ) {0} = 0 := by
    obtain ⟨φ, hφ, Q, hQ, hZero⟩ := hP ψ hψ
    refine ⟨φ, hφ, Q.map H, (ProbabilityMeasure.continuous_map hH).continuousAt.tendsto.comp hQ, ?_⟩
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hH.measurable (measurableSet_singleton _),
      he, hZero]
  refine (tendsto_measureReal_closedBall_of_subseq_weakLimits_singleton_eq_zero S 0 hr hS).congr fun n ↦ ?_
  rw [show (S n : Measure ℝ) = (P n : Measure ℝ).map H from rfl,
    map_measureReal_apply hH.measurable isClosed_closedBall.measurableSet]
  congr 1
  ext x
  change max 0 (x - c) ∈ closedBall 0 (r n) ↔ x ≤ c + r n
  rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _), max_le_iff,
    sub_le_iff_le_add, and_iff_right (hr' n), add_comm]

end NHBandPoisson

