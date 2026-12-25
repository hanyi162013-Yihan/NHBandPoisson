module

public import PeriodicBands.OriginalRowOrthonormalLabels

/-! # Exact row-label expansion of a determinant with arbitrary mean

Each row chooses either its deterministic row or one original noise label.
The resulting coefficients are deterministic determinants with coordinate
rows. This form avoids any fourth-moment requirement.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rowChoiceVector (K D : Matrix ι ι ℂ) (i : ι) (a : Option ι) : ι → ℂ :=
  match a with
  | none => D i
  | some j => Pi.single j (K i j)

def rowChoiceDeterminant (K D : Matrix ι ι ℂ) (a : ι → Option ι) : ℂ :=
  Matrix.det (fun i => rowChoiceVector K D i (a i))

theorem row_choice_vector_reconstruction (K D : Matrix ι ι ℂ) (x : ι → ι → ℝ) (i : ι) :
    (∑ a : Option ι, originalRowLabel a (x i) • rowChoiceVector K D i a) =
      fun j => K i j * (x i j : ℂ) + D i j := by
  ext j
  simp [Fintype.sum_option, originalRowLabel, rowChoiceVector, Finset.sum_apply,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_comm, add_comm]

theorem determinant_row_choice_expansion (K D : Matrix ι ι ℂ) (x : ι → ι → ℝ) :
    Matrix.det (fun i j => K i j * (x i j : ℂ) + D i j) =
      ∑ a : ι → Option ι, rowChoiceDeterminant K D a * ∏ i, originalRowLabel (a i) (x i) := by
  let f := (Matrix.detRowAlternating : (ι → ℂ) [⋀^ι]→ₗ[ℂ] ℂ).toMultilinearMap
  have h := f.map_sum (fun i a => originalRowLabel a (x i) • rowChoiceVector K D i a)
  simp_rw [row_choice_vector_reconstruction] at h
  change Matrix.det (fun i j => K i j * (x i j : ℂ) + D i j) = _ at h
  rw [h]
  apply Finset.sum_congr rfl
  intro a _
  have hs := f.map_smul_univ (fun i => originalRowLabel (a i) (x i))
    (fun i => rowChoiceVector K D i (a i))
  rw [hs]
  change (∏ i, originalRowLabel (a i) (x i)) * rowChoiceDeterminant K D a = _
  exact mul_comm _ _

end PeriodicBands
