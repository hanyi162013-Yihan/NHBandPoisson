module

public import PeriodicBands.AreaLogarithmicReturn

/-! # Removing regularization using only the negative logarithmic tail -/

@[expose] public section
noncomputable section
open Filter
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000

theorem tendsto_zero_from_negative_log_tails
    (error : ℕ → ℝ) (tail : ℝ → ℕ → ℝ) (regularized : ℝ → ℕ → ℝ)
    (hError : ∀ n, 0 ≤ error n) {A κ : ℝ} (hκ : 0 < κ)
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ n : ℕ in atTop, tail δ n < ε)
    (hRegularized : ∀ η : ℝ, 0 < η → Tendsto (regularized η) atTop (nhds 0))
    (hBound : ∀ n : ℕ, ∀ δ η : ℝ, 0 < δ → δ ≤ κ → 0 < η → η ≤ 1 →
      error n ≤ 2 * tail δ n + A * (η ^ 2 / (2 * δ ^ 2)) + regularized η n + A * η) :
    Tendsto error atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ₀, hδ₀, hSmallTail⟩ := hTail (ε / 8) (by positivity)
  let δ := min δ₀ κ
  have hδ : 0 < δ := lt_min hδ₀ hκ
  have hCost : Tendsto (fun η : ℝ => A * (η ^ 2 / (2 * δ ^ 2)) + A * η) (nhds 0) (nhds 0) := by
    have hc : Continuous (fun η : ℝ => A * (η ^ 2 / (2 * δ ^ 2)) + A * η) := by fun_prop
    have h := hc.tendsto (0 : ℝ)
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, mul_zero, add_zero] using! h
  have hSmallCost := (tendsto_order.mp hCost).2 (ε / 4) (by positivity)
  obtain ⟨r, hr, hCostBall⟩ := Metric.eventually_nhds_iff.mp hSmallCost
  let η := min (r / 2) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hCostη : A * (η ^ 2 / (2 * δ ^ 2)) + A * η < ε / 4 := by
    apply hCostBall
    rw [Real.dist_eq, sub_zero, abs_of_pos hη]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hSmallReg := (tendsto_order.mp (hRegularized η hη)).2 (ε / 4) (by positivity)
  filter_upwards [hSmallTail δ hδ (min_le_left _ _), hSmallReg] with n hnTail hnReg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hError n)]
  have h := hBound n δ η hδ (min_le_right _ _) hη hη1
  linarith

end PeriodicBands
