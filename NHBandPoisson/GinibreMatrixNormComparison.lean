module

public import NHBandPoisson.GinibreMatrixExponentialTaylor
public import NHBandPoisson.GinibreLocalAngularAlgebra

/-! Compare the matrix exponential's operator norm with the entrywise and Hilbert–Schmidt norms. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators NNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

theorem norm_le_ginibreMatrixOperatorNorm (X : M) : ‖X‖ ≤ ginibreMatrixOperatorNorm X := by
  have h₀ : 0 ≤ ginibreMatrixOperatorNorm X := by rw [ginibreMatrixOperatorNorm_eq]; positivity
  exact (Matrix.norm_le_iff h₀).mpr (norm_entry_le_ginibreMatrixOperatorNorm X)

theorem ginibreMatrixOperatorNorm_le (X : M) : ginibreMatrixOperatorNorm X ≤ (k:ℝ)*‖X‖ := by
  rw [ginibreMatrixOperatorNorm_eq]
  have h : (Finset.univ.sup fun i : F ↦ ∑ j : F, ‖X i j‖₊) ≤ (k:ℝ≥0)*‖X‖₊ := by
    apply Finset.sup_le
    intro i _
    calc
      _ ≤ ∑ _j : F, ‖X‖₊ := Finset.sum_le_sum fun j _ ↦ by
        exact_mod_cast Matrix.norm_entry_le_entrywise_sup_norm X (i:=i) (j:=j)
      _ = _ := by simp [nsmul_eq_mul]
  exact_mod_cast h

theorem ginibreMatrixOperatorNorm_le_hilbertSchmidt (X : M) :
    ginibreMatrixOperatorNorm X ≤ (k:ℝ)*Real.sqrt (ginibreHilbertSchmidtSq X) := by
  refine (ginibreMatrixOperatorNorm_le X).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (Real.le_sqrt (norm_nonneg _) (ginibreHilbertSchmidtSq_nonneg' X)).mpr
    (sq_norm_le_ginibreHilbertSchmidtSq X)

theorem norm_trace_le_card_mul_ginibreMatrixOperatorNorm (X : M) :
    ‖X.trace‖ ≤ (k:ℝ)*ginibreMatrixOperatorNorm X :=
  (norm_trace_le_card_mul_entrywise_norm X).trans
    (mul_le_mul_of_nonneg_left (norm_le_ginibreMatrixOperatorNorm X) (by positivity))

end NHBandPoisson
