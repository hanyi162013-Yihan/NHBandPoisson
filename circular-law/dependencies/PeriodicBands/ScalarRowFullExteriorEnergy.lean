module

public import PeriodicBands.CompoundFrameEnergyTesting
public import PeriodicBands.ScalarRowVolumeBounds

/-! # The exact scalar single-row bounds hold on every exterior vector, in every degree -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2500000

theorem scalar_row_energy_pos_of_endpoint {w : ℕ} (row : Fin (2 * w + 1) → ℂ) (z : ℂ)
    (hβ : row ⟨2 * w, by omega⟩ ≠ 0) : 0 < scalarRowEnergy row z := by
  exact (sq_pos_of_pos (norm_pos_iff.mpr hβ)).trans_le
    (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

theorem scalar_row_full_exterior_energy_bounds {w r : ℕ} (hw : 0 < w)
    (row : Fin (2 * w + 1) → ℂ) (z : ℂ) (hβ : row ⟨2 * w, by omega⟩ ≠ 0)
    (x : EuclideanSpace ℂ (Set.powersetCard (Fin (2 * w)) r)) :
    (‖row ⟨0, by omega⟩‖ ^ 2 * ‖row ⟨2 * w, by omega⟩‖ ^ 2 / scalarRowEnergy row z) * ‖x‖ ^ 2 ≤
        ‖(row ⟨2 * w, by omega⟩ • compound r (scalarRecurrenceTransfer row z)).toEuclideanLin x‖ ^ 2 ∧
      ‖(row ⟨2 * w, by omega⟩ • compound r (scalarRecurrenceTransfer row z)).toEuclideanLin x‖ ^ 2 ≤
        scalarRowEnergy row z * ‖x‖ ^ 2 := by
  apply scaled_compound_frame_energy_testing
  intro Q hQ
  have hS := scalar_row_energy_pos_of_endpoint row z hβ
  have hLower := scalar_row_volume_increment_endpoint_lower hw row z hβ Q hQ
  have hUpper := scalar_row_volume_increment_energy_upper hw row z hβ Q hQ
  refine ⟨(div_le_iff₀ hS).mpr ?_, hUpper⟩
  change ‖row ⟨0, by omega⟩‖ ^ 2 * ‖row ⟨2 * w, by omega⟩‖ ^ 2 ≤ scalarRowVolumeIncrement row z Q * scalarRowEnergy row z
  nlinarith

theorem scalar_row_full_exterior_operator_bound {w r : ℕ} (hw : 0 < w)
    (row : Fin (2 * w + 1) → ℂ) (z : ℂ) (hβ : row ⟨2 * w, by omega⟩ ≠ 0) :
    ‖(row ⟨2 * w, by omega⟩ • compound r (scalarRecurrenceTransfer row z)).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      scalarRowEnergy row z := by
  let T := (row ⟨2 * w, by omega⟩ • compound r (scalarRecurrenceTransfer row z)).toEuclideanLin.toContinuousLinearMap
  have hS := (scalar_row_energy_pos_of_endpoint row z hβ).le
  have hOp : ‖T‖ ≤ Real.sqrt (scalarRowEnergy row z) := by
    apply T.opNorm_le_bound (Real.sqrt_nonneg _)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hS]
    exact (scalar_row_full_exterior_energy_bounds hw row z hβ x).2
  have h := pow_le_pow_left₀ (norm_nonneg T) hOp 2
  rwa [Real.sq_sqrt hS] at h

end PeriodicBands
