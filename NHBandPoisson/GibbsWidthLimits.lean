module

public import NHBandPoisson.GibbsRangeScale
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Uniform control of the small-increment radius as the band grows. -/

@[expose] public section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem one_le_log_matrixSize {W ℓ : ℕ} (hW : 4 ≤ W) (hℓ : 0 < ℓ) :
    1 ≤ Real.log ((W * ℓ : ℕ) : ℝ) := by
  have hN : (4 : ℝ) ≤ ((W * ℓ : ℕ) : ℝ) := by
    exact_mod_cast hW.trans (Nat.le_mul_of_pos_right W hℓ)
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hN

theorem log_matrixSize_le_two_log_width {W ℓ : ℕ} (hℓ : 0 < ℓ) (h : ℓ ≤ W) :
    Real.log ((W * ℓ : ℕ) : ℝ) ≤ 2 * Real.log (W : ℝ) := by
  have hWpos : (0 : ℝ) < W := Nat.cast_pos.mpr (hℓ.trans_le h)
  have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  rw [Nat.cast_mul, Real.log_mul hWpos.ne' hℓpos.ne', two_mul]
  exact add_le_add_right (Real.log_le_log hℓpos (by exact_mod_cast h)) _

/-- For a logarithmic score threshold and ℓ ≤ W, the induced increment radius
is eventually smaller than any fixed positive bound, uniformly in ℓ. -/
theorem eventually_gibbsIncrementRadius_small {δ L D η : ℝ} (hδ : 0 < δ)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hη : 0 < η) :
    ∃ W₀ : ℕ, 4 ≤ W₀ ∧ L < (W₀ : ℝ) / 2 ∧
      ∀ W ℓ : ℕ, W₀ ≤ W → 0 < ℓ → ℓ ≤ W →
        gibbsIncrementRadius δ W L (D * Real.log ((W * ℓ : ℕ) : ℝ)) ≤ η := by
  let K := 1000 * (2 * L + Real.sqrt (28 * D)) / δ
  let f (W : ℝ) := Real.sqrt (2 * Real.log W / W)
  have hK : 0 ≤ K := by unfold K; positivity
  have hlog : Tendsto (fun W : ℝ ↦ Real.log W / W) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have harg : Tendsto (fun W : ℝ ↦ 2 * Real.log W / W) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using hlog.const_mul (2 : ℝ)
  have hf : Tendsto f atTop (𝓝 0) := by
    have hh := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp harg
    simpa only [f, Function.comp_def, Real.sqrt_zero] using hh
  have ht : Tendsto (fun W : ℕ ↦ K * f (W : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (hf.const_mul K).comp tendsto_natCast_atTop_atTop
  obtain ⟨W₁, hW₁⟩ := eventually_atTop.1 ((tendsto_order.1 ht).2 η hη)
  obtain ⟨W₂, hW₂⟩ := exists_nat_gt (2 * L)
  let W₀ := max W₁ (max W₂ 4)
  have h₁ : W₁ ≤ W₀ := le_max_left _ _
  have h₂ : W₂ ≤ W₀ := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : 4 ≤ W₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨W₀, h₄, ?_, ?_⟩
  · have h₂' : (W₂ : ℝ) ≤ W₀ := by exact_mod_cast h₂
    linarith only [hW₂.trans_le h₂']
  · intro W ℓ hW hℓ hℓW
    have hW' : (1 : ℝ) ≤ W := by exact_mod_cast (by omega : 1 ≤ W)
    have hWpos : (0 : ℝ) < W := zero_lt_one.trans_le hW'
    refine (gibbsIncrementRadius_le_logScale hδ hW' hL hD (one_le_log_matrixSize (h₄.trans hW) hℓ)).trans ?_
    calc
      _ ≤ K * f (W : ℝ) := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (log_matrixSize_le_two_log_width hℓ hℓW) hWpos.le)) hK
      _ ≤ η := (hW₁ W (h₁.trans hW)).le

end NHBandPoisson
