module

public import PeriodicBands.CoordinateExteriorFrame
public import PeriodicBands.GramColumnOverlapBound
public import PeriodicBands.InjectiveMiddleImage

/-! # Compound Gram columns remain actual decomposable vectors of full-rank frames -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2200000

theorem compound_matrix_isUnit {d : ℕ} (r : ℕ) (P : Matrix (Fin d) (Fin d) ℂ) (hP : IsUnit P) :
    IsUnit (compound r P) := by
  have hDet := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hLeft : compound r P⁻¹ * compound r P = 1 := by
    rw [← compound_mul, Matrix.nonsing_inv_mul _ hDet, compound_identity_matrix]
  have hRight : compound r P * compound r P⁻¹ = 1 := by
    rw [← compound_mul, Matrix.mul_nonsing_inv _ hDet, compound_identity_matrix]
  exact ⟨⟨compound r P, compound r P⁻¹, hRight, hLeft⟩, rfl⟩

theorem matrix_mul_coordinate_exterior_frame {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (I : Set.powersetCard (Fin d) r) : A * coordinateExteriorFrame I = A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm I) := by
  ext i j
  simp [coordinateExteriorFrame, Matrix.mul_apply, Matrix.one_apply]

theorem compound_gram_column_frame {d r : ℕ} (P : Matrix (Fin d) (Fin d) ℂ)
    (I : Set.powersetCard (Fin d) r) :
    ((compound r P).toEuclideanLin.toContinuousLinearMap).adjoint
      ((compound r P).toEuclideanLin (EuclideanSpace.single I 1)) =
        frameExteriorVector ((P.conjTranspose * P) * coordinateExteriorFrame I) := by
  rw [← LinearMap.adjoint_toContinuousLinearMap]
  change (compound r P).toEuclideanLin.adjoint
    ((compound r P).toEuclideanLin (EuclideanSpace.single I 1)) = _
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← compound_conjTranspose,
    ← LinearMap.comp_apply, ← to_euclidean_lin_mul, ← compound_mul,
    matrix_mul_coordinate_exterior_frame, frame_exterior_selected_columns]

theorem compound_gram_column_frame_posDef {d r : ℕ} (P : Matrix (Fin d) (Fin d) ℂ)
    (hP : IsUnit P) (I : Set.powersetCard (Fin d) r) :
    (((P.conjTranspose * P) * coordinateExteriorFrame I).conjTranspose *
      ((P.conjTranspose * P) * coordinateExteriorFrame I)).PosDef := by
  have hStar : IsUnit P.conjTranspose := by simpa only [Matrix.star_eq_conjTranspose] using hP.star
  have hE : ((coordinateExteriorFrame I).conjTranspose * coordinateExteriorFrame I).PosDef := by
    rw [coordinate_exterior_frame_gram]
    exact Matrix.PosDef.one
  exact unit_image_injective_gram_posDef (P.conjTranspose * P) (hStar.mul hP) (coordinateExteriorFrame I) hE

theorem compound_coordinate_column_nonzero {d r : ℕ} (P : Matrix (Fin d) (Fin d) ℂ)
    (hP : IsUnit P) (I : Set.powersetCard (Fin d) r) :
    (compound r P).toEuclideanLin (EuclideanSpace.single I 1) ≠ 0 := by
  rw [← coordinate_exterior_frame_vector, compound_frame_exterior_vector]
  apply frame_exterior_nonzero_of_gram_posDef
  apply unit_image_injective_gram_posDef P hP
  rw [coordinate_exterior_frame_gram]
  exact Matrix.PosDef.one

theorem compound_gram_column_overlap_lower {d r : ℕ} (P : Matrix (Fin d) (Fin d) ℂ)
    (hP : IsUnit P) (I : Set.powersetCard (Fin d) r)
    (u : EuclideanSpace ℂ (Set.powersetCard (Fin d) r)) :
    ‖(compound r P).toEuclideanLin (EuclideanSpace.single I 1)‖ *
      ‖inner ℂ u (normalizedFrameExterior ((P.conjTranspose * P) * coordinateExteriorFrame I))‖ ≤
        ‖(compound r P).toEuclideanLin u‖ := by
  have hUnit : ‖EuclideanSpace.single I (1 : ℂ)‖ = 1 := by simp
  have h := gram_column_normalized_overlap_lower (compound r P).toEuclideanLin.toContinuousLinearMap
    (EuclideanSpace.single I 1) u hUnit (compound_coordinate_column_nonzero P hP I)
  change ‖(compound r P).toEuclideanLin (EuclideanSpace.single I 1)‖ *
    ‖inner ℂ u (((‖((compound r P).toEuclideanLin.toContinuousLinearMap).adjoint
      ((compound r P).toEuclideanLin (EuclideanSpace.single I 1))‖⁻¹ : ℝ) : ℂ) •
      ((compound r P).toEuclideanLin.toContinuousLinearMap).adjoint
      ((compound r P).toEuclideanLin (EuclideanSpace.single I 1)))‖ ≤ ‖(compound r P).toEuclideanLin u‖ at h
  rw [compound_gram_column_frame] at h
  exact h

end PeriodicBands
