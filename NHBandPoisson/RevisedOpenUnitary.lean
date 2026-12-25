module

public import NHBandPoisson.RevisedOpenKacRice
public import NHBandPoisson.AdjugateBlockInvariance
public import NHBandPoisson.OpenRightProfileLaw

/-! Block conjugation leaves the trace insertion and each full block
of row insertions invariant. This permits a common mass-profile chart. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal Matrix

namespace NHBandPoisson.RevisedOpen

variable {W ℓ : ℕ}

def BlockInvariant (N : BandMatrix W ℓ → ℝ) : Prop :=
  ∀ (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ), (∀ b, U b*(U b)ᴴ=1) →
    ∀ S : BandMatrix W ℓ, N (diagonalBlockMatrix U*S*(diagonalBlockMatrix U)ᴴ)=N S

theorem trace_invariant (I : Finset (Fin ℓ)) : BlockInvariant (traceNumerator (W:=W) I) := by
  intro U hU S
  have hU' (b : Fin ℓ) : (U b)ᴴ*U b=1 := mul_eq_one_comm.mp (hU b)
  unfold traceNumerator
  rw [adjugate_unitary_conjugation _ _ (diagonalBlockMatrix_mul_conjTranspose U hU)]
  congr 2
  apply Finset.sum_congr rfl
  intro b _
  change (extractBlock (diagonalBlockMatrix U*S.adjugate*(diagonalBlockMatrix U)ᴴ) b b).trace=
    (extractBlock S.adjugate b b).trace
  rw [diagonalBlockMatrix_conjTranspose,extractBlock_mul_diagonalBlockMatrix,
    extractBlock_diagonalBlockMatrix_mul,Matrix.trace_mul_cycle,hU' b,one_mul]

def blockNumerator (b : Fin ℓ) (S : BandMatrix W ℓ) : ℝ :=
  ∑ j : Fin W, rowMarkedJacobianNumerator OpenAdjacent S (b,j)

theorem continuous_blockNumerator (b : Fin ℓ) : Continuous (blockNumerator (W:=W) b) :=
  continuous_finsetSum _ fun j _ ↦ continuous_rowMarkedJacobianNumerator OpenAdjacent (b,j)

theorem blockNumerator_eq (b : Fin ℓ) (S : BandMatrix W ℓ) :
    blockNumerator b S =
      (∑ c ∈ Finset.univ.filter (OpenAdjacent b),matrixSquareMass (extractBlock S.adjugate c b))/(3*(W:ℝ)) := by
  unfold blockNumerator rowMarkedJacobianNumerator
  rw [← Finset.sum_div]
  congr 1
  unfold matrixSquareMass
  rw [Finset.sum_comm (s:=Finset.univ.filter (OpenAdjacent b))]
  apply Finset.sum_congr rfl
  intro j _
  have h := Finset.sum_subtype_eq_sum_filter (s:=Finset.univ)
    (p:=fun a : Site W ℓ ↦ OpenAdjacent b a.1) (fun a ↦ ‖S.adjugate a (b,j)‖^2)
  rw [Finset.subtype_univ,Finset.sum_filter,Fintype.sum_prod_type] at h
  refine h.trans ?_
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : OpenAdjacent b c
  · simp only [hc,ite_true]
    rfl
  · simp [hc]

theorem block_invariant (b : Fin ℓ) : BlockInvariant (blockNumerator (W:=W) b) := by
  intro U hU S
  have hU' (c : Fin ℓ) : (U c)ᴴ*U c=1 := mul_eq_one_comm.mp (hU c)
  rw [blockNumerator_eq,blockNumerator_eq,
    adjugate_unitary_conjugation _ _ (diagonalBlockMatrix_mul_conjTranspose U hU)]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [diagonalBlockMatrix_conjTranspose,extractBlock_mul_diagonalBlockMatrix,
    extractBlock_diagonalBlockMatrix_mul,matrixSquareMass_mul_unitaryAdjoint _ (hU' b),
    matrixSquareMass_unitary_mul _ (hU' c)]

end NHBandPoisson.RevisedOpen
