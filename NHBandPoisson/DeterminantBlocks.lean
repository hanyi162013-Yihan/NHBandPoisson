module

public import NHBandPoisson.DeterminantPositivity
public import Mathlib.LinearAlgebra.Matrix.Block

/-! Independent amplitude and transverse column groups in a determinant moment. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

universe u

variable {J K : Type u} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

/-- Put the row moment on just the column block assigned to its row. -/
def assignedBlockMoments (A : J → Matrix J J ℂ) (B : K → Matrix K K ℂ) :
    J ⊕ K → Matrix (J ⊕ K) (J ⊕ K) ℂ :=
  Sum.elim (fun j ↦ Matrix.fromBlocks (A j) 0 0 0) (fun k ↦ Matrix.fromBlocks 0 0 0 (B k))

private theorem determinantMoment_assignedBlockGrams (A : J → Matrix J J ℂ) (B : K → Matrix K K ℂ) :
    determinantMoment (assignedBlockMoments (fun j ↦ A j * (A j)ᴴ) (fun k ↦ B k * (B k)ᴴ)) =
      determinantMoment (fun j ↦ A j * (A j)ᴴ) * determinantMoment (fun k ↦ B k * (B k)ᴴ) := by
  let S (i : J ⊕ K) : Type u := i.elim (fun _ ↦ J) (fun _ ↦ K)
  let (i : J ⊕ K) : Fintype (S i) := Sum.casesOn (motive := fun i ↦ Fintype (S i)) i
    (fun _ ↦ ‹Fintype J›) (fun _ ↦ ‹Fintype K›)
  let C : ∀ i, Matrix (J ⊕ K) (S i) ℂ := fun i ↦
    match i with
    | Sum.inl j => Matrix.of fun t s ↦ t.elim (fun u ↦ A j u s) (fun _ ↦ 0)
    | Sum.inr k => Matrix.of fun t s ↦ t.elim (fun _ ↦ 0) (fun v ↦ B k v s)
  have hGram : assignedBlockMoments (fun j ↦ A j * (A j)ᴴ) (fun k ↦ B k * (B k)ᴴ) =
      fun i ↦ C i * (C i)ᴴ := by
    funext i
    cases i <;> ext p q <;> cases p <;> cases q <;>
      simp [assignedBlockMoments, C, Matrix.mul_apply, Matrix.conjTranspose_apply] <;> rfl
  rw [hGram, determinantMoment_gram C, determinantMoment_gram A, determinantMoment_gram B]
  rw [← Equiv.sum_comp (Equiv.sumPiEquivProdPi S).symm]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro g _
  let H := Matrix.of (fun i j ↦ C i j ((Equiv.sumPiEquivProdPi S).symm (f, g) i))
  let L := Matrix.of (fun i j ↦ A i j (f i))
  let R := Matrix.of (fun i j ↦ B i j (g i))
  have he : H = Matrix.fromBlocks L 0 0 R := by
    ext i j
    cases i <;> cases j <;> rfl
  change ((‖H.det‖ ^ 2 : ℝ) : ℂ) = ((‖L.det‖ ^ 2 : ℝ) : ℂ) * ((‖R.det‖ ^ 2 : ℝ) : ℂ)
  rw [he, Matrix.det_fromBlocks_zero₂₁, norm_mul, mul_pow, Complex.ofReal_mul]

/-- A fixed assignment of rows to block-diagonal second moments factors into
one mixed determinant for each block. -/
theorem determinantMoment_assignedBlockMoments (A : J → Matrix J J ℂ) (B : K → Matrix K K ℂ)
    (hA : ∀ j, (A j).PosSemidef) (hB : ∀ k, (B k).PosSemidef) :
    determinantMoment (assignedBlockMoments A B) = determinantMoment A * determinantMoment B := by
  choose U hU using fun j ↦ exists_gram_of_posSemidef (A j) (hA j)
  choose V hV using fun k ↦ exists_gram_of_posSemidef (B k) (hB k)
  rw [show A = (fun j ↦ U j * (U j)ᴴ) from funext hU,
      show B = (fun k ↦ V k * (V k)ᴴ) from funext hV]
  exact determinantMoment_assignedBlockGrams U V

end NHBandPoisson
