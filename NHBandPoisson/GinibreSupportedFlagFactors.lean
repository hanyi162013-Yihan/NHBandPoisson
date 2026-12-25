module

public import NHBandPoisson.SchurFlagComplementSplit
public import NHBandPoisson.GinibreOrdinaryFactors

/-! The dual determinant factorization for a flag supported on amplitude coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {I O P S : Type*} [Fintype I] [Fintype O] [Fintype P] [Fintype S]
  [DecidableEq O] [DecidableEq P] [DecidableEq S] {k : ℕ}

def ginibreProjectedFlagMean (E Λ : S → Matrix I I ℂ)
    (Q : Matrix I (Fin k) ℂ) (U : Matrix I P ℂ) (A : Matrix (Fin k) (Fin k) ℂ) :
    Matrix P P ℂ :=
  Uᴴ * (∑ i, E i * (Q*A) * ((flagConstraintCovariance (Λ i) Q)⁻¹ * Qᴴ * Λ i)) * U

def ginibreProjectedFlagDualMatrix (E Λ : S → Matrix I I ℂ)
    (Q : Matrix I (Fin k) ℂ) (U : Matrix I P ℂ) (A : Matrix (Fin k) (Fin k) ℂ)
    (z : Fin k → ℂ) (ξ : S × (Fin k × Fin k) → ℂ) :
    Matrix (GinibreFlavorIndex P k) (GinibreFlavorIndex P k) ℂ :=
  ginibreDualityFlavorCovarianceMatrix (ginibreProjectedFlagMean E Λ Q U A) z
    (fun i ↦ Uᴴ * E i * U) (fun i ↦ flagComplementCovariance (Λ i) Q U) ξ

private theorem sum_fromBlocks_special (D : S → Matrix P P ℂ) :
    (∑ i, Matrix.fromBlocks (D i) 0 0 (0 : Matrix O O ℂ)) =
      Matrix.fromBlocks (∑ i, D i) 0 0 (0 : Matrix O O ℂ) := by
  ext (r|r) (s|s) <;>
    simp only [Matrix.sum_apply,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,Finset.sum_const_zero]

private theorem ginibreProjectedFlagMean_blockOrdinary (E Λ : S → Matrix I I ℂ)
    (Eₒ Λₒ : S → Matrix O O ℂ) (Q : Matrix I (Fin k) ℂ) (U : Matrix I P ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) :
    ginibreProjectedFlagMean (fun i ↦ Matrix.fromBlocks (E i) 0 0 (Eₒ i))
        (fun i ↦ Matrix.fromBlocks (Λ i) 0 0 (Λₒ i))
        (Matrix.fromRows Q 0) (schurFlagCoordinateComplement U) A =
      Matrix.fromBlocks (ginibreProjectedFlagMean E Λ Q U A) 0 0 (0 : Matrix O O ℂ) := by
  unfold ginibreProjectedFlagMean
  simp_rw [Matrix.mul_sum,Matrix.sum_mul,flagComplementRegressionTerm_blockOrdinary]
  exact sum_fromBlocks_special _

/-- Once the frame has been rotated into amplitude coordinates, the ordinary factors
have no dependence on the chosen amplitude frame. -/
theorem det_ginibreProjectedFlagDualMatrix_blockOrdinary (E Λ : S → Matrix I I ℂ)
    (b : O → S) (w : S → O → ℂ)
    (Q : Matrix I (Fin k) ℂ) (U : Matrix I P ℂ) (A : Matrix (Fin k) (Fin k) ℂ)
    (z : Fin k → ℂ) (ξ : S × (Fin k × Fin k) → ℂ) :
    (ginibreProjectedFlagDualMatrix
      (fun i ↦ Matrix.fromBlocks (E i) 0 0 (Matrix.diagonal (fun o ↦ if b o = i then 1 else 0)))
      (fun i ↦ Matrix.fromBlocks (Λ i) 0 0 (Matrix.diagonal (w i)))
      (Matrix.fromRows Q 0) (schurFlagCoordinateComplement U) A z ξ).det =
      (ginibreProjectedFlagDualMatrix E Λ Q U A z ξ).det *
        ∏ o : O, (ginibreOrdinaryCoordinateMatrix z (fun i ↦ w i o) (b o) ξ).det := by
  unfold ginibreProjectedFlagDualMatrix
  simp only [ginibreProjectedFlagMean_blockOrdinary,schurFlagCoordinateComplement_compress,
    flagComplementCovariance_blockOrdinary]
  exact det_ginibreDualityFlavorCovarianceMatrix_ordinarySpecial _ _ _ b w z ξ

end NHBandPoisson
