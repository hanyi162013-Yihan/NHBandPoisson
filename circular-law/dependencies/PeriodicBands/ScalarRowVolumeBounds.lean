module

public import PeriodicBands.PositiveDimensionRowIncrement

/-! # The exact physical scalar recurrence has the deterministic row-energy and endpoint bounds -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2200000

def scalarRowVolumeIncrement {w r : ℕ} (a : Fin (2 * w + 1) → ℂ) (z : ℂ)
    (Q : Matrix (Fin (2 * w)) (Fin r) ℂ) : ℝ :=
  ‖(a ⟨2 * w, by omega⟩ • compound r (scalarRecurrenceTransfer a z)).toEuclideanLin (frameExteriorVector Q)‖ ^ 2

def scalarRowEnergy {w : ℕ} (a : Fin (2 * w + 1) → ℂ) (z : ℂ) : ℝ :=
  ‖a ⟨2 * w, by omega⟩‖ ^ 2 + ∑ j : Fin (2 * w), ‖a ⟨j.val, by omega⟩ - if j.val = w then z else 0‖ ^ 2

theorem scalar_row_volume_increment_energy_upper {w r : ℕ} (hw : 0 < w)
    (a : Fin (2 * w + 1) → ℂ) (z : ℂ) (hβ : a ⟨2 * w, by omega⟩ ≠ 0)
    (Q : Matrix (Fin (2 * w)) (Fin r) ℂ) (hQ : Q.conjTranspose * Q = 1) :
    scalarRowVolumeIncrement a z Q ≤ scalarRowEnergy a z := by
  unfold scalarRowVolumeIncrement scalarRowEnergy
  rw [scalar_recurrence_eq_companion]
  exact positive_dimension_row_energy_upper (by omega) _ _ hβ Q hQ

theorem scalar_row_volume_increment_endpoint_lower {w r : ℕ} (hw : 0 < w)
    (a : Fin (2 * w + 1) → ℂ) (z : ℂ) (hβ : a ⟨2 * w, by omega⟩ ≠ 0)
    (Q : Matrix (Fin (2 * w)) (Fin r) ℂ) (hQ : Q.conjTranspose * Q = 1) :
    ‖a ⟨0, by omega⟩‖ ^ 2 * ‖a ⟨2 * w, by omega⟩‖ ^ 2 ≤ scalarRowEnergy a z * scalarRowVolumeIncrement a z Q := by
  have h := positive_dimension_row_endpoint_lower (d := 2 * w) (by omega)
    (fun j : Fin (2 * w) => a ⟨j.val, by omega⟩ - if j.val = w then z else 0)
    (a ⟨2 * w, by omega⟩) hβ Q hQ
  have hShift : (if (0 : ℕ) = w then z else 0) = 0 := if_neg (by omega)
  simpa only [scalarRowEnergy, scalarRowVolumeIncrement, scalar_recurrence_eq_companion, hShift,
    Fin.val_mk, sub_zero] using h

theorem scalar_row_volume_increment_pos {w r : ℕ} (hw : 0 < w)
    (a : Fin (2 * w + 1) → ℂ) (z : ℂ) (hα : a ⟨0, by omega⟩ ≠ 0) (hβ : a ⟨2 * w, by omega⟩ ≠ 0)
    (Q : Matrix (Fin (2 * w)) (Fin r) ℂ) (hQ : Q.conjTranspose * Q = 1) :
    0 < scalarRowVolumeIncrement a z Q := by
  have h := scalar_row_volume_increment_endpoint_lower hw a z hβ Q hQ
  have hEndpoints : 0 < ‖a ⟨0, by omega⟩‖ ^ 2 * ‖a ⟨2 * w, by omega⟩‖ ^ 2 :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hα)) (sq_pos_of_pos (norm_pos_iff.mpr hβ))
  have hNonneg : 0 ≤ scalarRowVolumeIncrement a z Q := sq_nonneg _
  by_contra hNot
  have hZero := le_antisymm (le_of_not_gt hNot) hNonneg
  rw [hZero, mul_zero] at h
  linarith

end PeriodicBands
