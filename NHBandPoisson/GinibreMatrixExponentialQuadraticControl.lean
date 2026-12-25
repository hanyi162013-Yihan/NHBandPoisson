module

public import NHBandPoisson.GinibreQuadraticMatrixControl
public import NHBandPoisson.GinibreMatrixExponentialTaylor
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! A second-order operator-norm expansion of the compact phase. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 7600000 in
theorem ginibreMatrixExponential_quadratic_control (hk : 0<k) (Z : M) {r : ℝ}
    (hr : 0≤r) (hr₁ : r≤1) (hZ : ‖Z‖≤r) :
    GinibreQuadraticMatrixControl r 4 (ginibreMatrixExponential Z) 1 Z ((1/2:ℂ) • Z^2) := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have h2 (X : M) : (1/2:ℝ) • X=(1/2:ℂ) • X := by
    rw [← Complex.coe_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  have h := norm_ginibreExp_sub_cubic_le Z (hZ.trans hr₁)
  change ‖ginibreMatrixExponential Z-(1+Z+(1/2:ℝ) • Z^2+(1/6:ℝ) • Z^3)‖≤_ at h
  rw [h2] at h
  refine ⟨by norm_num,by rw [norm_one]; norm_num,hZ.trans (by linarith only [hr]),?_,?_⟩
  · rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hZ 2))
      (norm_nonneg _)).trans ?_
    norm_num [norm_div]
    nlinarith only [sq_nonneg r]
  · have hE : ginibreMatrixExponential Z-1-Z-(1/2:ℂ) • Z^2 =
        (ginibreMatrixExponential Z-(1+Z+(1/2:ℂ) • Z^2+(1/6:ℝ) • Z^3))+(1/6:ℝ) • Z^3 := by abel
    rw [hE]
    have h4 : ‖Z‖^4≤r^3 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hZ 4).trans ?_
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hr _) hr₁
    have h3 : ‖(1/6:ℝ) • Z^3‖≤(1/6)*r^3 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0≤(1/6:ℝ))]
      exact mul_le_mul_of_nonneg_left ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hZ 3)) (by norm_num)
    refine (norm_add_le _ _).trans ((add_le_add h h3).trans ?_)
    have hE := mul_le_mul_of_nonneg_left h4 (Real.exp_nonneg 1)
    have hB := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (pow_nonneg hr 3)
    nlinarith only [hE,hB,pow_nonneg hr 3]

end NHBandPoisson
