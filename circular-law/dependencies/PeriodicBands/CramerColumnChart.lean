module

public import PeriodicBands.MaximalColumnMinor

/-! # Cramer's-rule entry bounds in a maximal column chart -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def maximalColumnChart {r k : ℕ} (P : Matrix (Fin r) (Fin k) ℂ) (c : Fin r → Fin k) :
    Matrix (Fin r) (Fin k) ℂ := (P.submatrix id c)⁻¹ * P

theorem maximal_column_chart_entry_bound {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (c : Fin r → Fin k)
    (hDet : (P.submatrix id c).det ≠ 0)
    (hMax : ∀ d : Fin r → Fin k, ‖(P.submatrix id d).det‖ ≤ ‖(P.submatrix id c).det‖)
    (i : Fin r) (j : Fin k) : ‖maximalColumnChart P c i j‖ ≤ 1 := by
  let A := P.submatrix id c
  let b := P.col j
  have hCramer := congrFun (A.det_smul_inv_mulVec_eq_cramer b (isUnit_iff_ne_zero.mpr hDet)) i
  have hUpdated : A.updateCol i b = P.submatrix id (Function.update c i j) := by
    ext row col
    by_cases h : col = i
    · subst col
      simp [A, b]
    · simp [A, b, Matrix.updateCol_apply, Function.update_apply, h]
  have hCoeff : (A⁻¹ *ᵥ b) i = maximalColumnChart P c i j := rfl
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, hUpdated, hCoeff] at hCramer
  have hNorm := congrArg norm hCramer
  rw [Complex.norm_mul] at hNorm
  have hBound := hNorm.trans_le (hMax (Function.update c i j))
  have hPos : 0 < ‖A.det‖ := norm_pos_iff.mpr hDet
  exact (mul_le_mul_iff_right₀ hPos).mp (by simpa only [mul_one] using hBound)

theorem coisometry_has_bounded_column_chart {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (hP : P * P.conjTranspose = 1) :
    ∃ c : Fin r → Fin k, Function.Injective c ∧ (P.submatrix id c).det ≠ 0 ∧
      ∀ i j, ‖maximalColumnChart P c i j‖ ≤ 1 := by
  obtain ⟨c, hc, hDet, hMax⟩ := coisometry_maximal_column_minor P hP
  exact ⟨c, hc, hDet, maximal_column_chart_entry_bound P c hDet hMax⟩

end PeriodicBands
