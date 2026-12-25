module

public import PeriodicBands.AlternatingMinorExpansion
public import PeriodicBands.AlternatingSumRestriction
public import PeriodicBands.CoordinateBoundaryDeterminant

/-! # The split boundary determinant has the exact complementary-compound coefficient matrix -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra Set.powersetCard
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

def boundaryCompoundCoefficient {m r d : ℕ} (h : r + m = Fintype.card (Fin d))
    (e : Fin d ≃ (Fin m ⊕ Fin r)) (P : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Set.powersetCard (Fin d) m) (Set.powersetCard (Fin d) r) ℂ :=
  fun I J => boundaryCoordinatePhase h e I * minor r P J (Set.powersetCard.compl h I)

theorem full_row_rectangular_minor {r d : ℕ} (Y : Matrix (Fin r) (Fin d) ℂ)
    (J : Set.powersetCard (Fin d) r) :
    minor r Y (fullFiniteRowSet r) J = (Y.submatrix id (ofFinEmbEquiv.symm J)).det := by
  unfold minor
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, full_finite_row_embedding_eq, id_eq]

theorem boundary_determinant_minor_expansion {m r d : ℕ} (h : r + m = Fintype.card (Fin d))
    (e : Fin d ≃ (Fin m ⊕ Fin r)) (P : Matrix (Fin d) (Fin d) ℂ)
    (X : Matrix (Fin m) (Fin d) ℂ) (Y : Matrix (Fin r) (Fin d) ℂ) :
    ((Matrix.fromRows X (Y * P)).submatrix e id).det =
      ∑ I : Set.powersetCard (Fin d) m, ∑ J : Set.powersetCard (Fin d) r,
        boundaryCompoundCoefficient h e P I J *
          ((X.submatrix id (ofFinEmbEquiv.symm I)).det *
            (Y.submatrix id (ofFinEmbEquiv.symm J)).det) := by
  let f := (Matrix.detRowAlternating : (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ).domDomCongr e
  have hLeft := alternating_row_minor_expansion (alternatingSumLeft f (Y * P)) X
  change ((Matrix.fromRows X (Y * P)).submatrix e id).det =
    ∑ I : Set.powersetCard (Fin d) m, (X.submatrix id (ofFinEmbEquiv.symm I)).det *
      ((Matrix.fromRows (coordinateExteriorFrame I).transpose (Y * P)).submatrix e id).det at hLeft
  rw [hLeft]
  apply Finset.sum_congr rfl
  intro I hI
  rw [coordinate_left_boundary_determinant h e I]
  have hCB := minor_mul r Y P (fullFiniteRowSet r) (Set.powersetCard.compl h I)
  simp only [full_row_rectangular_minor] at hCB
  rw [hCB, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  unfold boundaryCompoundCoefficient
  ring

end PeriodicBands
