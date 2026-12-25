module

public import PeriodicBands.WeakFloorInverseLogBudget
public import PeriodicBands.LogarithmicSingularCutoff

/-! # A residual norm exponential in a relative volume costs only log(w)/w of that volume -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def weakInverseRelativeVolumeConstant (δ c H : ℝ) : ℝ :=
  34 * (3 + 4 / c) * (Real.log (1 + 1 / δ) + 2 * Real.log 2 + 7 + 2 * H) +
    (1 + Real.log (1 + 2 / c))

theorem weak_inverse_relative_volume_constant_pos {δ c H : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hH : 0 ≤ H) :
    0 < weakInverseRelativeVolumeConstant δ c H := by
  have hLogδ : 0 ≤ Real.log (1 + 1 / δ) := Real.log_nonneg (by
    have : 0 ≤ 1 / δ := by positivity
    linarith)
  have hLogc : 0 ≤ Real.log (1 + 2 / c) := Real.log_nonneg (by
    have : 0 ≤ 2 / c := by positivity
    linarith)
  have hLog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  unfold weakInverseRelativeVolumeConstant
  positivity

theorem weak_inverse_volume_relative_budget {w : ℕ} (hw : 0 < w)
    {δ c H A : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (D : Matrix (Fin w) (Fin w) ℂ)
    (hD : Real.log (1 + ‖D‖) ≤ H * (1 + Real.log w) + A / w) :
    weakFloorInverseVolumeBudget δ c (logarithmicSingularCutoff c w) D ≤
      weakInverseRelativeVolumeConstant δ c H * w +
        2 * (3 + 4 / c) * (1 + Real.log w) / w * A := by
  let u := 1 + Real.log (w : ℝ)
  let B := Real.log (1 + 1 / δ) + 2 * Real.log 2 + 7 + 2 * H
  let K := 3 + 4 / c
  have hu : 1 ≤ u := by dsimp only [u]; linarith [Real.log_natCast_nonneg w]
  have hwR : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hBase : 0 ≤ Real.log (1 + 1 / δ) + 2 * Real.log 2 := by
    have hOne := Real.log_nonneg (show 1 ≤ 1 + 1 / δ by
      have : 0 ≤ 1 / δ := by positivity
      linarith)
    have hTwo := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    positivity
  have hB : 0 ≤ B := by dsimp only [B]; linarith
  have hTerm : Real.log (1 + 1 / δ) + 2 * Real.log 2 + 7 * Real.log w +
      2 * Real.log (1 + ‖D‖) ≤ B * u + 2 * A / w := by
    have hMul := mul_le_mul_of_nonneg_left hu hBase
    rw [show 2 * A / (w : ℝ) = 2 * (A / w) by ring]
    dsimp only [B, u] at *
    nlinarith
  have hTermNonneg : 0 ≤ B * u + 2 * A / w := by positivity
  have hQ := logarithmic_singular_cutoff_upper hc hw
  have hMul := mul_le_mul hQ hTerm
    (show 0 ≤ Real.log (1 + 1 / δ) + 2 * Real.log 2 + 7 * Real.log w +
      2 * Real.log (1 + ‖D‖) by
      have hDLog := Real.log_nonneg (show 1 ≤ 1 + ‖D‖ by linarith [norm_nonneg D])
      linarith [Real.log_natCast_nonneg w])
    (show 0 ≤ K * u by positivity)
  have hSquare := one_add_log_nat_square_linear hw
  have hLinear := mul_le_mul_of_nonneg_left hSquare (mul_nonneg hK hB)
  have hStart := weak_floor_inverse_volume_budget_log_upper (c := c)
    (q := logarithmicSingularCutoff c w) hw hδ D
  calc
    _ ≤ (logarithmicSingularCutoff c w : ℝ) *
        (Real.log (1 + 1 / δ) + 2 * Real.log 2 + 7 * Real.log w + 2 * Real.log (1 + ‖D‖)) +
        (w : ℝ) * (1 + Real.log (1 + 2 / c)) := hStart
    _ ≤ K * u * (B * u + 2 * A / w) + (w : ℝ) * (1 + Real.log (1 + 2 / c)) :=
      add_le_add hMul le_rfl
    _ = K * B * u ^ 2 + (w : ℝ) * (1 + Real.log (1 + 2 / c)) + 2 * K * u / w * A := by ring
    _ ≤ K * B * (34 * w) + (w : ℝ) * (1 + Real.log (1 + 2 / c)) + 2 * K * u / w * A :=
      add_le_add (add_le_add hLinear le_rfl) le_rfl
    _ = _ := by dsimp only [weakInverseRelativeVolumeConstant, B, K, u]; ring

end PeriodicBands
