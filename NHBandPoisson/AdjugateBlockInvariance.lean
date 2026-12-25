module

public import NHBandPoisson.AdjugatePinnedMass
public import NHBandPoisson.OpenBondProfile

/-! Block unitary changes of coordinates preserve the inverse-overlap
numerator, since they preserve the norm of each diagonal block. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem inverseOverlapAdjugateNumerator_eq_matrixSquareMass (S : BandMatrix W ℓ) :
    inverseOverlapAdjugateNumerator S=(∑ b : Fin ℓ, matrixSquareMass (extractBlock S.adjugate b b))/(W:ℝ) := by
  unfold inverseOverlapAdjugateNumerator
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  unfold matrixSquareMass
  exact Finset.sum_comm

theorem continuous_inverseOverlapAdjugateNumerator :
    Continuous (inverseOverlapAdjugateNumerator (W := W) (ℓ := ℓ)) := by
  unfold inverseOverlapAdjugateNumerator
  have hAdj : Continuous (fun S : BandMatrix W ℓ ↦ S.adjugate) := continuous_id.matrix_adjugate
  have h (b : Fin ℓ) (i j : Fin W) : Continuous (fun S : BandMatrix W ℓ ↦ ‖S.adjugate (b,i) (b,j)‖^2) :=
    ((hAdj.matrix_elem (b,i) (b,j)).norm).pow 2
  exact (continuous_finsetSum _ (fun b _ ↦ continuous_finsetSum _ (fun i _ ↦
    continuous_finsetSum _ (fun j _ ↦ h b i j)))).div_const _

theorem inverseOverlapAdjugateNumerator_blockConjugation
    (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) (hU : ∀ b, U b*(U b)ᴴ=1)
    (hU' : ∀ b, (U b)ᴴ*U b=1) (S : BandMatrix W ℓ) :
    inverseOverlapAdjugateNumerator (diagonalBlockMatrix U*S*(diagonalBlockMatrix U)ᴴ)=
      inverseOverlapAdjugateNumerator S := by
  rw [inverseOverlapAdjugateNumerator_eq_matrixSquareMass,inverseOverlapAdjugateNumerator_eq_matrixSquareMass,
    adjugate_unitary_conjugation _ _ (diagonalBlockMatrix_mul_conjTranspose U hU)]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [diagonalBlockMatrix_conjTranspose,extractBlock_mul_diagonalBlockMatrix,extractBlock_diagonalBlockMatrix_mul,
    matrixSquareMass_mul_unitaryAdjoint _ (hU' b),matrixSquareMass_unitary_mul _ (hU' b)]

end NHBandPoisson
