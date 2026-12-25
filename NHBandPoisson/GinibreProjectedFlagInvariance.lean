module

public import NHBandPoisson.GinibreSupportedFlagFactors
public import NHBandPoisson.ComplexUnitaryHaar

/-! The projected flavor matrix is unchanged by applying the same ambient unitary to the flag and the support projectors. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I P S : Type*} [Fintype I] [DecidableEq I]
  [Fintype P] [DecidableEq P] [Fintype S] {k : ℕ}

private theorem ambient_unitary_cancel {J : Type*}
    (T : ComplexUnitary I) (X : Matrix I J ℂ) :
    T.valᴴ * (T.val*X) = X := by
  rw [← Matrix.mul_assoc,complexUnitary_conjTranspose_mul T,Matrix.one_mul]

omit [Fintype P] [DecidableEq P] [Fintype S] in
theorem flagConstraintCovariance_ambientUnitary
    (T : ComplexUnitary I) (Λ : Matrix I I ℂ) (Q : Matrix I (Fin k) ℂ) :
    flagConstraintCovariance (T.val*Λ*T.valᴴ) (T.val*Q) = flagConstraintCovariance Λ Q := by
  simp only [flagConstraintCovariance,Matrix.conjTranspose_mul,Matrix.mul_assoc,ambient_unitary_cancel]

omit [Fintype P] [DecidableEq P] [Fintype S] in
theorem flagRowResidualCovariance_ambientUnitary
    (T : ComplexUnitary I) (Λ : Matrix I I ℂ) (Q : Matrix I (Fin k) ℂ) :
    flagRowResidualCovariance (T.val*Λ*T.valᴴ) (T.val*Q) =
      T.val * flagRowResidualCovariance Λ Q * T.valᴴ := by
  rw [flagRowResidualCovariance,flagConstraintCovariance_ambientUnitary,
    flagRowResidualCovariance, Matrix.mul_sub,Matrix.sub_mul]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,ambient_unitary_cancel]

omit [DecidableEq P] [Fintype S] in
theorem flagComplementCovariance_ambientUnitary
    (T : ComplexUnitary I) (Λ : Matrix I I ℂ) (Q : Matrix I (Fin k) ℂ) (U : Matrix I P ℂ) :
    flagComplementCovariance (T.val*Λ*T.valᴴ) (T.val*Q) (T.val*U) =
      flagComplementCovariance Λ Q U := by
  unfold flagComplementCovariance
  rw [flagRowResidualCovariance_ambientUnitary]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,ambient_unitary_cancel]

omit [Fintype P] [DecidableEq P] in
theorem ginibreProjectedFlagMean_ambientUnitary (T : ComplexUnitary I)
    (E Λ : S → Matrix I I ℂ) (Q : Matrix I (Fin k) ℂ) (U : Matrix I P ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) :
    ginibreProjectedFlagMean (fun i ↦ T.val*E i*T.valᴴ) (fun i ↦ T.val*Λ i*T.valᴴ)
      (T.val*Q) (T.val*U) A = ginibreProjectedFlagMean E Λ Q U A := by
  unfold ginibreProjectedFlagMean
  simp_rw [Matrix.mul_sum,Matrix.sum_mul,flagConstraintCovariance_ambientUnitary]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,ambient_unitary_cancel]

theorem ginibreProjectedFlagDualMatrix_ambientUnitary (T : ComplexUnitary I)
    (E Λ : S → Matrix I I ℂ) (Q : Matrix I (Fin k) ℂ) (U : Matrix I P ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (z : Fin k → ℂ) (ξ : S × (Fin k × Fin k) → ℂ) :
    ginibreProjectedFlagDualMatrix (fun i ↦ T.val*E i*T.valᴴ) (fun i ↦ T.val*Λ i*T.valᴴ)
      (T.val*Q) (T.val*U) A z ξ = ginibreProjectedFlagDualMatrix E Λ Q U A z ξ := by
  unfold ginibreProjectedFlagDualMatrix
  rw [ginibreProjectedFlagMean_ambientUnitary]
  simp_rw [flagComplementCovariance_ambientUnitary]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,ambient_unitary_cancel]

end NHBandPoisson
