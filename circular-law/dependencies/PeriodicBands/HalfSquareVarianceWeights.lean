module

public import PeriodicBands.FreshVarianceAlgebra

/-! # A fresh square retaining at least half the coordinates has uniformly comparable weights -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem half_square_variance_ratio_bounds {w s : ℕ} (hw : 0 < w) (hsw : s ≤ w) (hHalf : w ≤ 2 * s) :
    1 / 2 ≤ freshVarianceRatio w s ∧ freshVarianceRatio w s ≤ 1 := by
  have hwR : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hsR : (s : ℝ) ≤ w := by exact_mod_cast hsw
  have hHalfR : (w : ℝ) ≤ 2 * s := by exact_mod_cast hHalf
  have hLower : (1 / 2 : ℝ) ^ 2 ≤ (s : ℝ) / w := by
    apply (le_div_iff₀ hwR).mpr
    nlinarith
  have hUpper : (s : ℝ) / w ≤ 1 := (div_le_one hwR).mpr hsR
  constructor
  · have h := Real.sqrt_le_sqrt hLower
    norm_num only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
    exact h
  · have h := Real.sqrt_le_sqrt hUpper
    simpa only [freshVarianceRatio, Real.sqrt_one] using h

theorem half_square_rescaled_weights {w s : ℕ} (hw : 0 < w) (hsw : s ≤ w) (hHalf : w ≤ 2 * s)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) (θ : Fin s → Fin s → ℝ)
    (hθ : ∀ i j, θ i j ∈ Set.Icc ell L) :
    ∀ i j, freshVarianceRatio w s * θ i j ∈ Set.Icc (ell / 2) L := by
  obtain ⟨hLower, hUpper⟩ := half_square_variance_ratio_bounds hw hsw hHalf
  intro i j
  constructor
  · have h := mul_le_mul hLower (hθ i j).1 hell.le (by linarith : 0 ≤ freshVarianceRatio w s)
    linarith
  · have h := mul_le_mul hUpper (hθ i j).2 (hell.le.trans (hθ i j).1) (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [one_mul] using h

theorem fresh_weight_rescaling_entry {w s : ℕ} (hw : 0 < w) (hs : 0 < s) (θ x : ℝ) :
    (freshVarianceRatio w s * θ) * x / Real.sqrt s = θ * x / Real.sqrt w := by
  have hsRoot : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)).ne'
  have hwRoot : Real.sqrt (w : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hw)).ne'
  rw [freshVarianceRatio, Real.sqrt_div (Nat.cast_nonneg s)]
  field_simp

end PeriodicBands
