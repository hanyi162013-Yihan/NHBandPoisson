module

public import PeriodicBands.ComplexGaussianFullRank
public import Mathlib.Order.Preorder.Finite

/-! # Coordinate exterior basis vectors are the actual wedges of coordinate orthonormal frames -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra Set.powersetCard
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

def coordinateExteriorFrame {d r : ℕ} (I : Set.powersetCard (Fin d) r) : Matrix (Fin d) (Fin r) ℂ :=
  (1 : Matrix (Fin d) (Fin d) ℂ).submatrix id (ofFinEmbEquiv.symm I)

theorem full_finite_row_embedding_eq {r : ℕ} (i : Fin r) :
    ofFinEmbEquiv.symm (fullFiniteRowSet r) i = i := by
  have h := (ofFinEmbEquiv.symm (fullFiniteRowSet r)).strictMono.eq_id
  exact congrArg (fun f : Fin r → Fin r => f i) h

theorem frame_exterior_selected_columns {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (I : Set.powersetCard (Fin d) r) :
    frameExteriorVector (A.submatrix id (ofFinEmbEquiv.symm I)) =
      (compound r A).toEuclideanLin (EuclideanSpace.single I 1) := by
  ext J
  rw [to_euclidean_lin_apply_entry]
  change minor r (A.submatrix id (ofFinEmbEquiv.symm I)) J (fullFiniteRowSet r) =
    ∑ K, compound r A J K * (Pi.single I (1 : ℂ) : Set.powersetCard (Fin d) r → ℂ) K
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, compound_apply]
  unfold minor
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, full_finite_row_embedding_eq, id_eq]

theorem coordinate_exterior_frame_gram {d r : ℕ} (I : Set.powersetCard (Fin d) r) :
    (coordinateExteriorFrame I).conjTranspose * coordinateExteriorFrame I = 1 := by
  ext i j
  simp [coordinateExteriorFrame, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    (ofFinEmbEquiv.symm I).injective.eq_iff]

theorem compound_identity_matrix {d : ℕ} (r : ℕ) :
    compound r (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  simp only [compound, Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id]

theorem coordinate_exterior_frame_vector {d r : ℕ} (I : Set.powersetCard (Fin d) r) :
    frameExteriorVector (coordinateExteriorFrame I) = EuclideanSpace.single I 1 := by
  rw [coordinateExteriorFrame, frame_exterior_selected_columns, compound_identity_matrix, to_euclidean_lin_one]
  rfl

end PeriodicBands
