module

public import PeriodicBands.MatrixGramIsometry
public import PeriodicBands.CompoundGramColumns

/-! # Unitary base frames give orthonormal actual compound coordinates and actual selected decomposable frames -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2200000

theorem compound_orthonormal_columns {d : ℕ} (r : ℕ) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U.conjTranspose * U = 1) : (compound r U).conjTranspose * compound r U = 1 := by
  rw [← compound_conjTranspose, ← compound_mul, hU, compound_identity_matrix]

theorem unitary_selected_frame_gram {d r : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U.conjTranspose * U = 1) (I : Set.powersetCard (Fin d) r) :
    (U * coordinateExteriorFrame I).conjTranspose * (U * coordinateExteriorFrame I) = 1 := by
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (coordinateExteriorFrame I).conjTranspose * (U.conjTranspose * U) * coordinateExteriorFrame I := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hU, Matrix.mul_one, coordinate_exterior_frame_gram]

theorem selected_frame_exterior_compound_column {d r : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (I : Set.powersetCard (Fin d) r) :
    frameExteriorVector (U * coordinateExteriorFrame I) =
      (compound r U).toEuclideanLin (EuclideanSpace.single I 1) := by
  rw [← coordinate_exterior_frame_vector, compound_frame_exterior_vector]

end PeriodicBands
