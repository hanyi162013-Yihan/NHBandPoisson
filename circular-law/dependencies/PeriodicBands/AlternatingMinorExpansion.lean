module

public import PeriodicBands.CoordinateExteriorFrame

/-! # Every alternating row form expands in the actual ordered minors of its input -/

@[expose] public section
noncomputable section
open Matrix Set.powersetCard
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

theorem alternating_row_minor_expansion {m d : ℕ}
    (f : (Fin d → ℂ) [⋀^Fin m]→ₗ[ℂ] ℂ) (X : Matrix (Fin m) (Fin d) ℂ) :
    f X = ∑ I : Set.powersetCard (Fin d) m,
      (X.submatrix id (ofFinEmbEquiv.symm I)).det * f (coordinateExteriorFrame I).transpose := by
  let B := (Pi.basisFun ℂ (Fin d)).exteriorPower m
  let L := exteriorPower.alternatingMapLinearEquiv f
  have h := congrArg L (B.sum_repr (exteriorPower.ιMulti ℂ m X))
  simp only [map_sum, map_smul] at h
  dsimp only [L] at h
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro I hI
  have hCoeff : B.repr (exteriorPower.ιMulti ℂ m X) I =
      (X.submatrix id (ofFinEmbEquiv.symm I)).det := by
    rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
    rfl
  rw [hCoeff, smul_eq_mul]
  congr 1
  change L ((Pi.basisFun ℂ (Fin d)).exteriorPower m I) = _
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  congr 1
  ext i j
  simp [coordinateExteriorFrame, Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]

end PeriodicBands
