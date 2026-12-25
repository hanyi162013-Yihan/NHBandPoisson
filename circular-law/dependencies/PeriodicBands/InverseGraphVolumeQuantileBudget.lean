module

public import PeriodicBands.ReciprocalSingularLogSum
public import PeriodicBands.RectangularGraphSingularLog
public import PeriodicBands.MatrixInverseSingularQuantiles
public import PeriodicBands.LeastSingularInverseNorm

/-! # A floor for the bottom singular values and quantiles for the rest control inverse volume -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
attribute [local instance] Classical.propDecidable

theorem graph_volume_from_operator_and_tail_quantiles {w q : ℕ} (hw : 0 < w)
    (B : Matrix (Fin w) (Fin w) ℂ) {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hNorm : ‖B‖ ≤ R)
    (hQuantile : ∀ j : Fin w, q ≤ j.val →
      matrixSingularValues B j ≤ K * w / (j.val + 1 : ℕ)) :
    graphLogVolume B ≤ (q : ℝ) * Real.log (1 + R) +
      (w : ℝ) * (1 + Real.log (1 + K)) := by
  have hEach (j : Fin w) : Real.log (1 + matrixSingularValues B j ^ 2) / 2 ≤
      (if j.val < q then Real.log (1 + R) else 0) +
        Real.log (1 + K * w / (j.val + 1 : ℕ)) := by
    have hNonneg : 0 ≤ matrixSingularValues B j := B.toEuclideanLin.singularValues_nonneg j
    have hHalf := half_log_one_add_square_le_log_one_add hNonneg
    by_cases hj : j.val < q
    · rw [if_pos hj]
      have hSing : matrixSingularValues B j ≤ R :=
        (singular_value_le_operator_norm B.toEuclideanLin j).trans hNorm
      have hLog := Real.log_le_log (by positivity : 0 < 1 + matrixSingularValues B j)
        (add_le_add (le_refl 1) hSing)
      have hExtra : 0 ≤ Real.log (1 + K * w / (j.val + 1 : ℕ)) :=
        Real.log_nonneg (by
          have h : 0 ≤ K * w / (j.val + 1 : ℕ) := by positivity
          linarith)
      linarith
    · rw [if_neg hj, zero_add]
      exact hHalf.trans (Real.log_le_log (by positivity)
        (add_le_add (le_refl 1) (hQuantile j (by omega))))
  have hCard : (Finset.univ.filter (fun j : Fin w => j.val < q)).card ≤ q := by
    have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun j : Fin w => j.val < q))
      (t := Finset.range q) (fun j : Fin w => j.val)
      (fun j hj => Finset.mem_range.mpr ((Finset.mem_filter.mp hj).2))
      (fun _ _ _ _ h => Fin.val_injective h)
    simpa only [Finset.card_range] using h
  have hSmall : (∑ j : Fin w, if j.val < q then Real.log (1 + R) else 0) ≤
      (q : ℝ) * Real.log (1 + R) := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (Real.log_nonneg (by linarith))
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hEach j)
  rw [Finset.sum_add_distrib] at hSum
  have hFormula : graphLogVolume B =
      ∑ j : Fin w, Real.log (1 + matrixSingularValues B j ^ 2) / 2 := by
    rw [← rectangularGraphLogVolume_square_eq, rectangularGraphLogVolume_singular_sum]
    rw [Fintype.card_fin]
    simp only [Finset.sum_div]
  rw [hFormula]
  exact hSum.trans (add_le_add hSmall (reciprocal_singular_log_sum hK hw))

theorem inverse_graph_volume_from_floor_and_quantiles {w q : ℕ} (hw : 0 < w) (hq : 1 ≤ q)
    (A : Matrix (Fin w) (Fin w) ℂ) {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    (hFloor : τ ≤ matrixSingularValues A (w - 1))
    (hQuantile : ∀ j : Fin w, q ≤ j.val → c * j.val / w ≤
      matrixSingularValues A (w - j.val - 1)) :
    graphLogVolume A⁻¹ ≤ (q : ℝ) * Real.log (1 + 1 / τ) +
      (w : ℝ) * (1 + Real.log (1 + 2 / c)) := by
  have hUnit := isUnit_of_least_singular_lower hw A hτ hFloor
  have hNorm := inverse_operator_norm_of_least_singular_lower hw A hτ hFloor
  apply graph_volume_from_operator_and_tail_quantiles hw A⁻¹ (by positivity) (by positivity) hNorm
  intro j hj
  have hwR : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hjNat : 0 < j.val := by omega
  have hjR : (0 : ℝ) < j.val := Nat.cast_pos.mpr hjNat
  have hLower : c * j.val / w ≤ matrixSingularValues A (Fintype.card (Fin w) - j.val - 1) := by
    simpa only [Fintype.card_fin] using hQuantile j hj
  let j' : Fin (Fintype.card (Fin w)) := ⟨j.val, by simpa only [Fintype.card_fin] using j.isLt⟩
  have hInv := matrix_inverse_singular_quantile_upper A hUnit j'
    (by positivity : 0 < c * j.val / w) hLower
  dsimp only [j'] at hInv
  apply hInv.trans
  have hjOne : ((j.val + 1 : ℕ) : ℝ) ≤ 2 * j.val := by exact_mod_cast (show j.val + 1 ≤ 2 * j.val by omega)
  have hDen : c * (j.val + 1 : ℕ) / 2 ≤ c * j.val := by nlinarith
  calc
    1 / (c * j.val / w) = (w : ℝ) / (c * j.val) := by field_simp
    _ ≤ (w : ℝ) / (c * (j.val + 1 : ℕ) / 2) :=
      div_le_div_of_nonneg_left hwR.le (by positivity) hDen
    _ = (2 / c) * w / (j.val + 1 : ℕ) := by field_simp

end PeriodicBands
