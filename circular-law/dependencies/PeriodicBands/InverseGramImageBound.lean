module

public import PeriodicBands.InverseRowGramQuantile

/-! # A polynomial homogeneous image bound from inverse row-Gram trace

Unlike a determinant/cofactor estimate, this costs only sqrt(r) when all
r row distances are bounded below. This will replace sparse nets in the
least-singular-value argument.
-/

@[expose] public section
noncomputable section
open Module Matrix
open scoped BigOperators ComplexOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem inverse_row_gram_trace_image_bound {r w : ℕ} (hr : 0 < r)
    (A : Matrix (Fin r) (Fin w) ℂ) (hA : (A * A.conjTranspose).PosDef)
    {K : ℝ} (hK : 0 ≤ K) (hTrace : ((A * A.conjTranspose)⁻¹).trace.re ≤ K)
    (x : EuclideanSpace ℂ (Fin r)) :
    ‖x‖ ^ 2 ≤ K * ‖A.toEuclideanLin.adjoint x‖ ^ 2 := by
  let U := A.toEuclideanLin.adjoint
  let i : Fin r := ⟨r - 1, by omega⟩
  have hn : finrank ℂ (EuclideanSpace ℂ (Fin r)) = r := by simp
  have hQ := inverse_row_gram_singular_quantile A hA i
  have hCount : r - i.val = 1 := by dsimp only [i]; omega
  rw [hCount, Nat.cast_one] at hQ
  have hNonneg := U.isPositive_adjoint_comp_self.nonneg_eigenvalues hn i
  have hLambda : U.singularValues i ^ 2 = U.isSymmetric_adjoint_comp_self.eigenvalues hn i :=
    U.sq_singularValues_fin hn i
  have hQL : 1 ≤ K * U.isSymmetric_adjoint_comp_self.eigenvalues hn i := by
    apply hQ.trans
    rw [← hLambda]
    exact mul_le_mul_of_nonneg_right hTrace (sq_nonneg _)
  have hEnergy := symmetric_rayleigh_prefix_lower (U.adjoint ∘ₗ U)
    U.isSymmetric_adjoint_comp_self hn i x (by
      intro j hj
      have : ¬i < j := by dsimp only [i]; omega
      exact False.elim (this hj))
  rw [adjoint_self_rayleigh_eq_norm_sq] at hEnergy
  calc
    ‖x‖ ^ 2 ≤ (K * U.isSymmetric_adjoint_comp_self.eigenvalues hn i) * ‖x‖ ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hQL (sq_nonneg ‖x‖)
    _ = K * (U.isSymmetric_adjoint_comp_self.eigenvalues hn i * ‖x‖ ^ 2) := by ring
    _ ≤ K * ‖U x‖ ^ 2 := mul_le_mul_of_nonneg_left hEnergy hK

theorem separated_rows_adjoint_image_lower {r w : ℕ} (hr : 0 < r)
    (A : Matrix (Fin r) (Fin w) ℂ) {τ : ℝ} (hτ : 0 < τ)
    (hA : (A * A.conjTranspose).PosDef)
    (hTrace : ((A * A.conjTranspose)⁻¹).trace.re ≤ (r : ℝ) / τ ^ 2)
    (x : EuclideanSpace ℂ (Fin r)) :
    τ / Real.sqrt r * ‖x‖ ≤ ‖A.toEuclideanLin.adjoint x‖ := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have h := inverse_row_gram_trace_image_bound hr A hA (by positivity) hTrace x
  have hRoot : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hrR
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow, div_pow, Real.sq_sqrt hrR.le]
  have hMul := mul_le_mul_of_nonneg_left h (sq_nonneg τ)
  have hBound : τ ^ 2 * ‖x‖ ^ 2 ≤ (r : ℝ) * ‖A.toEuclideanLin.adjoint x‖ ^ 2 := by
    convert hMul using 1
    field_simp [hτ.ne']
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hrR).mpr (by simpa only [mul_comm] using hBound)

end PeriodicBands
