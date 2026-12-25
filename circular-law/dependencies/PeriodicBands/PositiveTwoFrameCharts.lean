module

public import PeriodicBands.TwoFrameUniformCharts

/-! # Positive-energy costs absorb both two-frame chart factors -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

def twoFrameDeterminantCost (C : ℝ) : ℝ := C * (1 + 3 * Real.log 2) + Real.log 2

theorem twoFrameDeterminantCost_pos {C : ℝ} (hC : 0 ≤ C) : 0 < twoFrameDeterminantCost C := by
  have hLog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  unfold twoFrameDeterminantCost
  positivity

theorem two_frame_positive_energy_cutoff {C q r w V E H a : ℝ}
    (hC : 0 ≤ C) (hq : 1 ≤ q) (hrw : r ≤ w) (hw : 0 ≤ w) (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hHeight : H ≤ V + E / 2 + 3 * w * Real.log 2) (hChart : Real.exp (-w * Real.log 2) ≤ a) :
    Real.exp (-twoFrameDeterminantCost C * q * (w + V + E)) ≤ a * Real.exp (-C * q * (r + H)) := by
  have hLog : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  let T := w + V + E
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hwT : w ≤ T := by dsimp only [T]; linarith
  have hBody : r + H ≤ (1 + 3 * Real.log 2) * T := by
    have hScale := mul_le_mul_of_nonneg_left hwT (show 0 ≤ 3 * Real.log 2 by positivity)
    dsimp only [T] at *
    nlinarith
  have hBodyCost := mul_le_mul_of_nonneg_left hBody (mul_nonneg hC (by linarith : 0 ≤ q))
  have hQT : T ≤ q * T := by nlinarith
  have hChartCost := mul_le_mul_of_nonneg_right (hwT.trans hQT) hLog
  have hExponent : -twoFrameDeterminantCost C * q * T ≤ -w * Real.log 2 - C * q * (r + H) := by
    unfold twoFrameDeterminantCost
    nlinarith only [hBodyCost, hChartCost]
  calc
    _ ≤ Real.exp (-w * Real.log 2 - C * q * (r + H)) := Real.exp_le_exp.mpr hExponent
    _ = Real.exp (-w * Real.log 2) * Real.exp (-C * q * (r + H)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hChart (Real.exp_pos _).le

theorem orthonormal_frame_maximal_chart_exponential {w r : ℕ}
    (U : Matrix (Fin w) (Fin r) ℂ) (hU : U.conjTranspose * U = 1) (I : Fin r ↪o Fin w)
    (hMax : ∀ d : Fin r → Fin w, ‖(U.submatrix d id).det‖ ≤ ‖(U.submatrix I id).det‖) :
    Real.exp (-(Real.log 2 / 2) * w) ≤ ‖(U.submatrix I id).det‖ := by
  obtain ⟨d, hd⟩ := orthonormal_frame_has_large_coordinate_minor U hU
  exact hd.trans (hMax d)

theorem binomial_half_chart_cost_le_ambient (w r : ℕ) (hrw : r ≤ w) :
    Real.log (w.choose r : ℝ) / 2 + (r : ℝ) / 2 * Real.log 2 ≤ (w : ℝ) * Real.log 2 := by
  have hChoose : (0 : ℝ) < w.choose r := by exact_mod_cast Nat.choose_pos hrw
  have hChooseBound : (w.choose r : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast Nat.choose_le_two_pow w r
  have hLog := Real.log_le_log hChoose hChooseBound
  rw [Real.log_pow] at hLog
  have hWR : (r : ℝ) ≤ w := by exact_mod_cast hrw
  have hScale := mul_le_mul_of_nonneg_right hWR (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  linarith

theorem two_frame_uniform_positive_chart_budget {w r : ℕ}
    (P Q : Matrix (Fin w) (Fin r) ℂ) (hP : P.conjTranspose * P = 1) (hQ : Q.conjTranspose * Q = 1) :
    ∃ I J : Fin r ↪o Fin w, IsUnit (P.submatrix I id) ∧ IsUnit (Q.submatrix J id) ∧
      Real.exp (-(w : ℝ) * Real.log 2) ≤ ‖(P.submatrix I id).det‖ * ‖(Q.submatrix J id).det‖ ∧
      ∀ (D : Matrix (Fin r) (Fin r) ℂ) (Zoff : Matrix (Fin w) (Fin w) ℂ),
        graphLogVolume (twoFrameFreshDeformation P Q D Zoff I J) ≤
          graphLogVolume D + matrixFrobeniusSq Zoff / 2 + 3 * (w : ℝ) * Real.log 2 := by
  obtain ⟨I, hI, hMaxI, _, hCostI, _, _⟩ := orthonormal_frame_maximum_coordinate_chart_D1 P hP
  obtain ⟨J, hJ, hMaxJ, _, hCostJ, _, _⟩ := orthonormal_frame_maximum_coordinate_chart_D1 Q hQ
  have hrw : r ≤ w := by simpa only [Fintype.card_fin] using! Fintype.card_le_of_injective I I.injective
  have hBound := binomial_half_chart_cost_le_ambient w r hrw
  have hIExp := orthonormal_frame_maximal_chart_exponential P hP I hMaxI
  have hJExp := orthonormal_frame_maximal_chart_exponential Q hQ J hMaxJ
  have hPair := mul_le_mul hIExp hJExp (Real.exp_pos _).le (norm_nonneg _)
  rw [← Real.exp_add] at hPair
  have hPair' : Real.exp (-(w : ℝ) * Real.log 2) ≤ ‖(P.submatrix I id).det‖ * ‖(Q.submatrix J id).det‖ := by
    convert hPair using 1 <;> congr 1 <;> ring
  refine ⟨I, J, hI, hJ, hPair', ?_⟩
  intro D Zoff
  have hFresh := two_frame_fresh_deformation_graph_budget P Q hP hQ D Zoff I J
  have hWR : (r : ℝ) ≤ w := by exact_mod_cast hrw
  have hScale := mul_le_mul_of_nonneg_right hWR (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  linarith

end PeriodicBands
