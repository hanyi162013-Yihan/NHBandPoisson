module

public import EllipticLaw.Section4.PermanentBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Adding a nonnegative deterministic-shift variance and normalizing costs at most n log(1+tau) in permanent pressure -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

def normalizedAddedProfile {ι : Type*} (V D : Matrix ι ι ℝ) (τ : ℝ) : Matrix ι ι ℝ :=
  (1 + τ)⁻¹ • (V + τ • D)

theorem normalized_added_profile_log_permanent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V D : Matrix ι ι ℝ) (hV : ∀ i j, 0 ≤ V i j) (hD : ∀ i j, 0 ≤ D i j)
    {τ : ℝ} (hτ : 0 ≤ τ) (hPositive : 0 < Matrix.permanent V) :
    0 < Matrix.permanent (normalizedAddedProfile V D τ) ∧
    -Real.log (Matrix.permanent (normalizedAddedProfile V D τ)) ≤
      -Real.log (Matrix.permanent V) + Fintype.card ι * Real.log (1 + τ) := by
  have hOne : 0 < 1 + τ := by linarith
  have hMonotone := EllipticLaw.Section4.permanent_mono V (V + τ • D) hV (fun i j => by
    change V i j ≤ V i j + τ * D i j
    exact le_add_of_nonneg_right (mul_nonneg hτ (hD i j)))
  have hSum : 0 < Matrix.permanent (V + τ • D) := hPositive.trans_le hMonotone
  have hPos : 0 < Matrix.permanent (normalizedAddedProfile V D τ) := by
    rw [normalizedAddedProfile, Matrix.permanent_smul]
    exact mul_pos (pow_pos (inv_pos.mpr hOne) _) hSum
  have hEq : Real.log (Matrix.permanent (normalizedAddedProfile V D τ)) =
      -(Fintype.card ι : ℝ) * Real.log (1 + τ) + Real.log (Matrix.permanent (V + τ • D)) := by
    rw [normalizedAddedProfile, Matrix.permanent_smul,
      Real.log_mul (pow_ne_zero _ (inv_ne_zero hOne.ne')) hSum.ne', Real.log_pow, Real.log_inv]
    ring
  refine ⟨hPos, ?_⟩
  have hLog := Real.log_le_log hPositive hMonotone
  rw [hEq]
  linarith

end PeriodicBands
