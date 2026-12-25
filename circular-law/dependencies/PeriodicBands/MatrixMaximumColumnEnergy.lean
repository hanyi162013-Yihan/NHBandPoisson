module

public import PeriodicBands.EuclideanRowRestriction
public import EllipticLaw.Appendix.MatrixFrobeniusMoment

/-! # A concrete column captures at least the average Hilbert-Schmidt energy -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

theorem matrix_frobenius_sq_column_sum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) : EllipticLaw.matrixFrobeniusSq A =
      ∑ j, ‖A.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 := by
  unfold EllipticLaw.matrixFrobeniusSq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  change (∑ i, ‖A i j‖ ^ 2) = ‖WithLp.toLp 2 (A *ᵥ Pi.single j 1)‖ ^ 2
  rw [Matrix.mulVec_single_one, EuclideanSpace.norm_sq_eq]
  rfl

theorem matrix_energy_exists_column {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (A : Matrix ι κ ℂ) : ∃ j : κ, EllipticLaw.matrixFrobeniusSq A ≤
      (Fintype.card κ : ℝ) * ‖A.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 := by
  obtain ⟨j, hj, hMax⟩ := Finset.exists_max_image Finset.univ
    (fun k : κ => ‖A.toEuclideanLin (EuclideanSpace.single k 1)‖ ^ 2) Finset.univ_nonempty
  refine ⟨j, ?_⟩
  rw [matrix_frobenius_sq_column_sum]
  calc
    _ ≤ ∑ _k : κ, ‖A.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 :=
      Finset.sum_le_sum (fun k hk => hMax k hk)
    _ = _ := by simp

end PeriodicBands
