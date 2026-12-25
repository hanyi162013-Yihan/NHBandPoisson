module

public import PeriodicBands.RectangularGraphSingularLog
public import PeriodicBands.RectangularColumnPadding

/-! # Actual graph volume at a bounded operator scale -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

theorem rectangular_graph_volume_pointwise_norm_budget {w m : ℕ} (A : Matrix (Fin w) (Fin m) ℂ)
    {t : ℝ} (ht : 0 ≤ t) (hA : ∀ x, ‖A.toEuclideanLin x‖ ≤ t * ‖x‖) :
    rectangularGraphLogVolume A ≤ (m : ℝ) / 2 * Real.log (1 + t ^ 2) := by
  have hNorm : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ t := A.toEuclideanLin.toContinuousLinearMap.opNorm_le_bound ht hA
  have hSing (i : ℕ) : matrixSingularValues A i ≤ t := (singular_value_le_operator_norm A.toEuclideanLin i).trans hNorm
  have hLog (i : ℕ) : Real.log (1 + matrixSingularValues A i ^ 2) ≤ Real.log (1 + t ^ 2) :=
    Real.log_le_log (by positivity) (add_le_add (le_refl _) (pow_le_pow_left₀ (A.toEuclideanLin.singularValues_nonneg i) (hSing i) 2))
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin (Fintype.card (Fin m))) _ => hLog i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSum
  rw [rectangularGraphLogVolume_singular_sum]
  nlinarith only [hSum]

theorem graphLogVolume_pointwise_norm_budget {w : ℕ} (A : Matrix (Fin w) (Fin w) ℂ)
    {t : ℝ} (ht : 0 ≤ t) (hA : ∀ x, ‖A.toEuclideanLin x‖ ≤ t * ‖x‖) :
    graphLogVolume A ≤ (w : ℝ) / 2 * Real.log (1 + t ^ 2) := by
  rw [← rectangularGraphLogVolume_square_eq]
  exact rectangular_graph_volume_pointwise_norm_budget A ht hA

theorem graphLogVolume_sqrt_operator_budget {w : ℕ} (A : Matrix (Fin w) (Fin w) ℂ)
    {H : ℝ} (hH : 0 ≤ H) (hA : ∀ x, ‖A.toEuclideanLin x‖ ≤ Real.sqrt H * ‖x‖) :
    graphLogVolume A ≤ (w : ℝ) / 2 * Real.log (1 + H) := by
  have h := graphLogVolume_pointwise_norm_budget A (Real.sqrt_nonneg H) hA
  rwa [Real.sq_sqrt hH] at h

end PeriodicBands
