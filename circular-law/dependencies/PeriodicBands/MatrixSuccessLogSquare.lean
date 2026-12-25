module

public import PeriodicBands.SpectralLogSquareBudget
public import PeriodicBands.EmpiricalNegativeLog
public import PeriodicBands.FiniteOriginalMatrixLaw

/-! # The squared-log consequence of the actual C.10 matrix event -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem fourth_root_le_sqrt_nat {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt M := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) (by norm_num)

theorem finite_spectral_success_least_floor {M : ℕ} (v : ℕ → ℕ) (r a d : ℕ) (K : ℝ)
    (e : VariableBlockIndex v r ≃ Fin M) (A : Matrix (Fin M) (Fin M) ℂ)
    (hA : A ∉ FiniteMatrixSpectralFailure v r a d K e) :
    ∀ j < M, 1 / (M : ℝ) ^ a ≤ matrixSingularValues A (M - j - 1) := by
  have hLeast : 1 / (M : ℝ) ^ a ≤ matrixSingularValues A (M - 1) := by
    apply le_of_not_gt
    intro h
    exact hA ((finiteMatrixSpectralFailure_iff v r a d K e A).mpr (Or.inl h))
  intro j hj
  apply hLeast.trans
  change A.toEuclideanLin.singularValues (M - 1) ≤ A.toEuclideanLin.singularValues (M - j - 1)
  exact A.toEuclideanLin.singularValues_antitone (by omega)

theorem finite_spectral_success_quantile {M : ℕ} (hM : 1 ≤ M)
    (v : ℕ → ℕ) (r a d : ℕ) (K : ℝ)
    (e : VariableBlockIndex v r ≃ Fin M) (A : Matrix (Fin M) (Fin M) ℂ)
    (hA : A ∉ FiniteMatrixSpectralFailure v r a d K e) :
    ∀ j < M, Real.sqrt M ≤ (j : ℝ) →
      (1 / (K * finiteMatrixScale v r e A ^ d)) * ((j : ℝ) / M) ^ d ≤
        matrixSingularValues A (M - j - 1) := by
  intro j hj hSqrt
  apply le_of_not_gt
  intro h
  apply hA
  apply (finiteMatrixSpectralFailure_iff v r a d K e A).mpr
  exact Or.inr ⟨⟨j, hj⟩, (fourth_root_le_sqrt_nat hM).trans hSqrt, h⟩

theorem finiteMatrixScale_ge_one {M : ℕ} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) (A : Matrix (Fin M) (Fin M) ℂ) :
    1 ≤ finiteMatrixScale v r e A := coarseHilbertSchmidtScale_ge_one _ _

theorem finite_spectral_success_log_square_bound {M : ℕ} (hM : 1 ≤ M)
    (v : ℕ → ℕ) (r a d : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (e : VariableBlockIndex v r ≃ Fin M) (A : Matrix (Fin M) (Fin M) ℂ)
    (hA : A ∉ FiniteMatrixSpectralFailure v r a d K e) :
    empiricalNegativeLogSquare M (fun j => matrixSingularValues A (M - j - 1)) ≤
      32 * (a : ℝ) ^ 2 + 3 * Real.log K ^ 2 +
        3 * (d : ℝ) ^ 2 * finiteMatrixScale v r e A ^ 2 + 96 * (d : ℝ) ^ 2 :=
  spectral_mean_negative_log_square_bound hM a d _ hK (finiteMatrixScale_ge_one v r e A)
    (finite_spectral_success_least_floor v r a d K e A hA)
    (finite_spectral_success_quantile hM v r a d K e A hA)

end PeriodicBands
