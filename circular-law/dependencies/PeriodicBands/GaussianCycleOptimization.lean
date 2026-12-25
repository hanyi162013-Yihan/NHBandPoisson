module

public import PeriodicBands.GaussianCycleCutoff

/-! # Optimizing the cycle parameters leaves a boundary cost of order d and an explicit vanishing bulk error -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem gaussian_cycle_budget_optimized {b : ℕ} (hb : 36 ≤ b)
    {C₀ C₁ C₂ n d a q : ℝ} (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂)
    (hn : 0 < n) (hd : 0 ≤ d)
    (ha : a ≤ C₁ * n + C₂ * d * Real.log (b : ℝ))
    (hq : q / n ≤ Real.log 3 / (gaussianCycleCutoff b : ℝ) +
      (2 * a / n) / gaussianCycleCutoff b +
      (3 : ℝ) ^ gaussianCycleCutoff b * (2 + 2 ^ gaussianCycleCutoff b) *
        (C₀ / b) / gaussianCycleCutoff b) :
    q ≤ (4 * C₂ * Real.log 36) * d + n * gaussianCycleError C₀ C₁ b := by
  let k := (gaussianCycleCutoff b : ℝ)
  have hk : 0 < k := Nat.cast_pos.mpr (gaussian_cycle_cutoff_pos hb)
  have hk1 : 1 ≤ k := by
    change (1 : ℝ) ≤ (gaussianCycleCutoff b : ℝ)
    exact_mod_cast (show 1 ≤ gaussianCycleCutoff b from gaussian_cycle_cutoff_pos hb)
  have hAct := gaussian_cycle_cutoff_activity_bound hb hC₀
  have hActDiv : (3 : ℝ) ^ gaussianCycleCutoff b * (2 + 2 ^ gaussianCycleCutoff b) *
      (C₀ / b) / k ≤ 3 * C₀ * (1 / 6 : ℝ) ^ gaussianCycleCutoff b :=
    (div_le_self (by positivity) hk1).trans hAct
  have hLog := mul_le_mul_of_nonneg_left (gaussian_cycle_cutoff_log_bound hb)
    (mul_nonneg hC₂ hd)
  have hCost : 2 * a / k ≤ 2 * C₁ * n / k + (4 * C₂ * Real.log 36) * d := by
    apply (div_le_iff₀ hk).2
    rw [add_mul, div_mul_cancel₀ _ hk.ne']
    change C₂ * d * Real.log (b : ℝ) ≤ C₂ * d * (2 * k * Real.log 36) at hLog
    nlinarith
  have hQ : q ≤ n * Real.log 3 / k + 2 * a / k +
      n * ((3 : ℝ) ^ gaussianCycleCutoff b * (2 + 2 ^ gaussianCycleCutoff b) * (C₀ / b) / k) := by
    have h := (div_le_iff₀ hn).1 hq
    convert h using 1 <;> dsimp only [k] <;> field_simp <;> ring
  calc
    q ≤ n * Real.log 3 / k + 2 * a / k +
        n * ((3 : ℝ) ^ gaussianCycleCutoff b * (2 + 2 ^ gaussianCycleCutoff b) * (C₀ / b) / k) := hQ
    _ ≤ n * Real.log 3 / k + (2 * C₁ * n / k + (4 * C₂ * Real.log 36) * d) +
        n * (3 * C₀ * (1 / 6 : ℝ) ^ gaussianCycleCutoff b) := by
      exact add_le_add (add_le_add le_rfl hCost) (mul_le_mul_of_nonneg_left hActDiv hn.le)
    _ = _ := by dsimp only [gaussianCycleError, k]; ring

end PeriodicBands
