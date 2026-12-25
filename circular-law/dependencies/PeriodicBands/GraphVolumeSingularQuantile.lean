module

public import PeriodicBands.RectangularGraphSingularLog

/-! # A singular quantile is bounded exponentially in graph volume per preceding dimension -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

theorem matrix_singular_graph_log_quantile {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (k : ℕ) (hk : k < N) :
    (k + 1 : ℕ) * Real.log (1 + matrixSingularValues A k ^ 2) ≤ 2 * graphLogVolume A := by
  classical
  let a : Fin N := ⟨k, hk⟩
  have hTerm : ∀ j ∈ Finset.Iic a,
      Real.log (1 + matrixSingularValues A k ^ 2) ≤ Real.log (1 + matrixSingularValues A j ^ 2) := by
    intro j hj
    have hjiFin : j ≤ a := Finset.mem_Iic.mp hj
    have hji : j.val ≤ k := hjiFin
    exact Real.log_le_log (by positivity) (add_le_add le_rfl
      (pow_le_pow_left₀ (A.toEuclideanLin.singularValues_nonneg k)
        (A.toEuclideanLin.singularValues_antitone hji) 2))
  have hSum := (Finset.sum_le_sum hTerm).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => Real.log_nonneg (by nlinarith [sq_nonneg (matrixSingularValues A j)])))
  simp only [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, a] at hSum
  have hV := rectangularGraphLogVolume_singular_sum A
  rw [rectangularGraphLogVolume_square_eq] at hV
  rw [Fintype.card_fin] at hV
  change graphLogVolume A = (∑ i : Fin N, Real.log (1 + matrixSingularValues A i ^ 2)) / 2 at hV
  exact hSum.trans_eq (by rw [hV]; ring)

theorem matrix_singular_le_exp_graph_quantile {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (k : ℕ) (hk : k < N) :
    matrixSingularValues A k ≤ Real.exp (graphLogVolume A / (k + 1 : ℕ)) := by
  by_cases hs : 0 < matrixSingularValues A k
  · have h := matrix_singular_graph_log_quantile A k hk
    have hLog := Real.log_le_log (sq_pos_of_pos hs)
      (show matrixSingularValues A k ^ 2 ≤ 1 + matrixSingularValues A k ^ 2 by linarith)
    rw [Real.log_pow] at hLog
    norm_num only [Nat.cast_ofNat] at hLog
    have hScaled := mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg (k + 1))
    have hK : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hExponent : Real.log (matrixSingularValues A k) ≤ graphLogVolume A / (k + 1 : ℕ) := by
      apply (le_div_iff₀ hK).mpr
      nlinarith
    exact (Real.exp_log hs).symm.trans_le (Real.exp_le_exp.mpr hExponent)
  · exact (le_of_not_gt hs).trans (Real.exp_pos _).le

theorem matrix_half_singular_graph_bound {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    matrixSingularValues A (N / 2) ≤ Real.exp (2 * graphLogVolume A / N) := by
  have hk : N / 2 < N := Nat.div_lt_self hN (by norm_num)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hK : (0 : ℝ) < (N / 2 + 1 : ℕ) := by positivity
  have hDim : (N : ℝ) ≤ 2 * (N / 2 + 1 : ℕ) := by exact_mod_cast (show N ≤ 2 * (N / 2 + 1) by omega)
  have hScaled := mul_le_mul_of_nonneg_left hDim (graphLogVolume_nonneg A)
  have hExponent : graphLogVolume A / (N / 2 + 1 : ℕ) ≤ 2 * graphLogVolume A / N := by
    apply (div_le_div_iff₀ hK hN').mpr
    nlinarith
  exact (matrix_singular_le_exp_graph_quantile A (N / 2) hk).trans (Real.exp_le_exp.mpr hExponent)

end PeriodicBands
