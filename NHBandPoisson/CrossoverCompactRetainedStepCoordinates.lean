module

public import NHBandPoisson.CrossoverCompactEnergyChartCutoff
public import NHBandPoisson.GinibreMatrixNormComparison

/-! Retained group steps can be recovered in the same Frobenius
coordinates used in the reduced Gaussian integral. -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped BigOperators

namespace NHBandPoisson

local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "V[" k "]" => (Fin k × Fin k → ℝ)

set_option maxHeartbeats 2000000 in
theorem exists_crossoverCompactRetainedStep_readout (k : ℕ) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (L : U[k] → V[k])
    (hL : ∀ x : V[k], crossoverCompactHeatCoordinates 1 x ∈ Metric.ball (0 : V[k]) r →
      L (ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates 1 x)) = x) :
    ∃ q : ℝ, 0 < q ∧ ∀ u : U[k], ginibreAngularStepEnergy u < q →
      u ∈ ginibreHermitianCoordinateExp '' Metric.ball (0 : V[k]) r ∧
      (u.val = ginibreMatrixExponential (Complex.I • crossoverCompactFrobeniusCoordinates k (L u))) ∧
      ∀ p, |L u p| ≤ ε := by
  let v := min r (ε / Real.sqrt 2)
  have hv : 0 < v := lt_min hr (div_pos hε (Real.sqrt_pos.2 (by norm_num)))
  obtain ⟨q, hq, H⟩ := exists_ginibreAngularStepEnergy_sublevel_subset_exp_ball k hv
  refine ⟨q,hq,?_⟩
  intro u hu
  obtain ⟨y,hy,he⟩ := H u hu
  let w := @crossoverCompactFrobeniusWeight k
  let x (p : Fin k × Fin k) := y p / w p
  have hw (p : Fin k × Fin k) : w p ≠ 0 := by unfold w crossoverCompactFrobeniusWeight; split_ifs <;> positivity
  have hC : crossoverCompactHeatCoordinates 1 x = y := by
    funext p
    simp only [crossoverCompactHeatCoordinates, Real.sqrt_one, one_mul, x]
    change w p * (y p / w p) = y p
    rw [mul_comm, div_mul_cancel₀ _ (hw p)]
  have hyr : y ∈ Metric.ball (0 : V[k]) r := Metric.ball_subset_ball (min_le_left _ _) hy
  have hRead : L u = x := by rw [← he, ← hC]; exact hL x (hC ▸ hyr)
  refine ⟨⟨y,hyr,he⟩, ?_, ?_⟩
  · rw [hRead, ← he, ← hC]
    exact ginibreHermitianCoordinateExp_crossoverCompactHeatCoordinates_one_val k x
  · intro p
    rw [hRead]
    have hxv : crossoverCompactHeatCoordinates 1 x ∈ Metric.ball (0 : V[k]) v := hC ▸ hy
    refine (abs_le_of_crossoverCompactHeatCoordinates_one_mem_ball k x hv.le hxv p).trans ?_
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.sqrt_nonneg _)).trans_eq
      (by field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)])

theorem crossoverCompactFrobeniusCoordinates_size_of_abs_le (k : ℕ) (x : V[k])
    {ε : ℝ} (hε : 0 ≤ ε) (hx : ∀ p, |x p| ≤ ε) :
    let Ξ := crossoverCompactFrobeniusCoordinates k x
    ginibreHilbertSchmidtSq Ξ ≤ ((k : ℝ) * ε)^2 ∧
      ginibreMatrixOperatorNorm Ξ ≤ (k : ℝ)^2 * ε := by
  intro Ξ
  have hHS : ginibreHilbertSchmidtSq Ξ ≤ ((k : ℝ) * ε)^2 := by
    rw [ginibreHilbertSchmidtSq_crossoverCompactFrobeniusCoordinates]
    calc
      _ ≤ ∑ _p : Fin k × Fin k, ε^2 := Finset.sum_le_sum fun p _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx p) 2
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul]
        ring
  refine ⟨hHS,(ginibreMatrixOperatorNorm_le_hilbertSchmidt Ξ).trans ?_⟩
  have hSqrt := Real.sqrt_le_sqrt hHS
  rw [Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg k) hε)] at hSqrt
  exact (mul_le_mul_of_nonneg_left hSqrt (Nat.cast_nonneg k)).trans_eq (by ring)

end NHBandPoisson
