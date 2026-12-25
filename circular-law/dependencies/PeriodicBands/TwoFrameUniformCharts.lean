module

public import PeriodicBands.TwoFrameFreshDeformation

/-! # Simultaneous two-frame charts fixed before the fresh square -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem two_frame_uniform_fresh_charts {n m r : ℕ}
    (L : Matrix (Fin n) (Fin r) ℂ) (Q : Matrix (Fin m) (Fin r) ℂ)
    (hL : L.conjTranspose * L = 1) (hQ : Q.conjTranspose * Q = 1) :
    ∃ I : Fin r ↪o Fin n, ∃ J : Fin r ↪o Fin m,
      IsUnit (L.submatrix I id) ∧ IsUnit (Q.submatrix J id) ∧
      1 / Real.sqrt (n.choose r : ℝ) ≤ ‖(L.submatrix I id).det‖ ∧
      1 / Real.sqrt (m.choose r : ℝ) ≤ ‖(Q.submatrix J id).det‖ ∧
      ∀ (D : Matrix (Fin r) (Fin r) ℂ) (Zoff : Matrix (Fin n) (Fin m) ℂ),
        graphLogVolume (twoFrameFreshDeformation L Q D Zoff I J) ≤ graphLogVolume D + matrixFrobeniusSq Zoff / 2 +
          Real.log (n.choose r : ℝ) / 2 + Real.log (m.choose r : ℝ) / 2 + 2 * (r : ℝ) * Real.log 2 := by
  obtain ⟨I, hI, _, hMinorI, hCostI, _, _⟩ := orthonormal_frame_maximum_coordinate_chart_D1 L hL
  obtain ⟨J, hJ, _, hMinorJ, hCostJ, _, _⟩ := orthonormal_frame_maximum_coordinate_chart_D1 Q hQ
  refine ⟨I, J, hI, hJ, hMinorI, hMinorJ, ?_⟩
  intro D Zoff
  have h := two_frame_fresh_deformation_graph_budget L Q hL hQ D Zoff I J
  linarith

theorem binomial_chart_cost_le_ambient (w r : ℕ) (hrw : r ≤ w) :
    Real.log (w.choose r : ℝ) + 2 * (r : ℝ) * Real.log 2 ≤ 3 * (w : ℝ) * Real.log 2 := by
  have hChoose : (0 : ℝ) < w.choose r := by exact_mod_cast Nat.choose_pos hrw
  have hChooseBound : (w.choose r : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast Nat.choose_le_two_pow w r
  have hLog := Real.log_le_log hChoose hChooseBound
  rw [Real.log_pow] at hLog
  have hWR : (r : ℝ) ≤ w := by exact_mod_cast hrw
  have hScale := mul_le_mul_of_nonneg_right hWR (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  linarith

theorem two_frame_square_chart_factorization_budget {w r : ℕ}
    (L Q : Matrix (Fin w) (Fin r) ℂ)
    (hL : L.conjTranspose * L = 1) (hQ : Q.conjTranspose * Q = 1) :
    ∃ I J : Fin r ↪o Fin w, IsUnit (L.submatrix I id) ∧ IsUnit (Q.submatrix J id) ∧
      1 / Real.sqrt (w.choose r : ℝ) ≤ ‖(L.submatrix I id).det‖ ∧
      1 / Real.sqrt (w.choose r : ℝ) ≤ ‖(Q.submatrix J id).det‖ ∧
      ∀ (D : Matrix (Fin r) (Fin r) ℂ) (Z : Matrix (Fin w) (Fin w) ℂ),
        (‖(L.conjTranspose * Z * Q + D).det‖ = ‖(L.submatrix I id).det‖ *
          ‖(Z.submatrix I J + twoFrameFreshDeformation L Q D (offTestedRectangle Z I J) I J).det‖ *
            ‖(Q.submatrix J id).det‖) ∧
        graphLogVolume (twoFrameFreshDeformation L Q D (offTestedRectangle Z I J) I J) ≤
          graphLogVolume D + matrixFrobeniusSq (offTestedRectangle Z I J) / 2 + 3 * (w : ℝ) * Real.log 2 := by
  obtain ⟨I, J, hI, hJ, hMinorI, hMinorJ, hBudget⟩ := two_frame_uniform_fresh_charts L Q hL hQ
  have hrw : r ≤ w := by simpa only [Fintype.card_fin] using! Fintype.card_le_of_injective I I.injective
  have hCost := binomial_chart_cost_le_ambient w r hrw
  refine ⟨I, J, hI, hJ, hMinorI, hMinorJ, ?_⟩
  intro D Z
  refine ⟨two_frame_fresh_rectangle_determinant_norm L Q D Z I J hI hJ, ?_⟩
  have h := hBudget D (offTestedRectangle Z I J)
  linarith

end PeriodicBands
