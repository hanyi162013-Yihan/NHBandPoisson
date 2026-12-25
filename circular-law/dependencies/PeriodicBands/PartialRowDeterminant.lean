module

public import PeriodicBands.DeterminantRowChoiceExpansion
public import BernoulliLinearAlgebra.ThreeBlockMaskComparison
public import Mathlib.LinearAlgebra.Matrix.Block

/-! # Coordinate-row determinants are complementary minors

A partial matching is extended to a permutation. Reindexing its columns
makes the selected coordinate rows an identity block, so a triangular
determinant gives the complementary minor without an invertibility premise.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rowMatchingPermutation (I : Finset ι) (f : I ↪ ι) : Equiv.Perm ι :=
  Classical.choose (Equiv.Perm.exists_extending_pair
    (fun i : I => i.val) f Subtype.val_injective f.injective)

theorem rowMatchingPermutation_apply (I : Finset ι) (f : I ↪ ι) (i : I) :
    rowMatchingPermutation I f i = f i :=
  Classical.choose_spec (Equiv.Perm.exists_extending_pair
    (fun i : I => i.val) f Subtype.val_injective f.injective) i

def partialRowMatrix (D : Matrix ι ι ℂ) (I : Finset ι) (f : I → ι) : Matrix ι ι ℂ :=
  fun i => if hi : i ∈ I then Pi.single (f ⟨i, hi⟩) 1 else D i

def selectedRowPredicate (I : Finset ι) (i : ι) : Prop := i ∈ I

instance selectedRowPredicate_decidable (I : Finset ι) : DecidablePred (selectedRowPredicate I) :=
  fun i => inferInstanceAs (Decidable (i ∈ I))

def partialComplementMatrix (D : Matrix ι ι ℂ) (I : Finset ι) (f : I ↪ ι) :
    Matrix {i : ι // ¬selectedRowPredicate I i} {i : ι // ¬selectedRowPredicate I i} ℂ :=
  fun i j => D i (rowMatchingPermutation I f j)

theorem partial_row_determinant_norm (D : Matrix ι ι ℂ) (I : Finset ι) (f : I ↪ ι) :
    ‖(partialRowMatrix D I f).det‖ = ‖(partialComplementMatrix D I f).det‖ := by
  classical
  let σ := rowMatchingPermutation I f
  let A := (partialRowMatrix D I f).submatrix id σ
  have hSelected : Matrix.toSquareBlockProp A (selectedRowPredicate I) = 1 := by
    ext i j
    have hσi : σ i.val = f i := rowMatchingPermutation_apply I f i
    have hσj : σ j.val = f j := rowMatchingPermutation_apply I f j
    simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply, A, Matrix.submatrix_apply,
      id_eq, partialRowMatrix, dif_pos i.property, Pi.single_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      simp [hσi]
    · have hne : f i ≠ σ j.val := by
        rw [hσj]
        exact f.injective.ne hij
      simp [hne, Ne.symm hne, hij]
  have hZero : ∀ i, i ∈ I → ∀ j, j ∉ I → A i j = 0 := by
    intro i hi j hj
    have hσi : σ i = f ⟨i, hi⟩ := rowMatchingPermutation_apply I f ⟨i, hi⟩
    have hne : f ⟨i, hi⟩ ≠ σ j := by
      rw [← hσi]
      exact σ.injective.ne (fun h => hj (h ▸ hi))
    simp [A, partialRowMatrix, hi, Pi.single_apply, hne]
  have hComp : Matrix.toSquareBlockProp A (fun i => ¬selectedRowPredicate I i) = partialComplementMatrix D I f := by
    ext i j
    have hi : i.val ∉ I := i.property
    simp [Matrix.toSquareBlockProp_def, A, partialRowMatrix, partialComplementMatrix, hi, σ]
  have hDet := Matrix.twoBlockTriangular_det' A (selectedRowPredicate I) hZero
  rw [hSelected, Matrix.det_one, one_mul, hComp] at hDet
  calc
    ‖(partialRowMatrix D I f).det‖ = ‖A.det‖ :=
      (BernoulliLinearAlgebra.norm_det_submatrix_equiv_equiv_complex (Equiv.refl ι) σ
        (partialRowMatrix D I f)).symm
    _ = ‖(partialComplementMatrix D I f).det‖ := congrArg norm hDet

theorem partial_row_determinant_zero_of_not_injective (D : Matrix ι ι ℂ) (I : Finset ι)
    (f : I → ι) (hf : ¬Function.Injective f) : (partialRowMatrix D I f).det = 0 := by
  classical
  unfold Function.Injective at hf
  push_neg at hf
  obtain ⟨i, j, hij, hne⟩ := hf
  apply Matrix.det_zero_of_row_eq (i := i.val) (j := j.val)
  · exact fun h => hne (Subtype.ext h)
  · simp [partialRowMatrix, i.property, j.property, hij]

end PeriodicBands
