module

public import PeriodicBands.CoordinateExteriorFrame
public import BernoulliLinearAlgebra.JacobiConcrete
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # A coordinate left boundary extracts the complementary minor, with an actual unit-modulus permutation phase -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra Set.powersetCard
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

def boundaryCoordinatePhase {m r d : ℕ} (h : r + m = Fintype.card (Fin d))
    (e : Fin d ≃ (Fin m ⊕ Fin r)) (I : Set.powersetCard (Fin d) m) : ℂ :=
  ((Equiv.Perm.sign (e.trans (subsetSplitEquiv h I)) : ℤ) : ℂ)

theorem boundary_coordinate_phase_norm {m r d : ℕ} (h : r + m = Fintype.card (Fin d))
    (e : Fin d ≃ (Fin m ⊕ Fin r)) (I : Set.powersetCard (Fin d) m) :
    ‖boundaryCoordinatePhase h e I‖ = 1 := by
  unfold boundaryCoordinatePhase
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e.trans (subsetSplitEquiv h I))) with hs | hs <;> simp [hs]

theorem coordinate_left_boundary_determinant {m r d : ℕ} (h : r + m = Fintype.card (Fin d))
    (e : Fin d ≃ (Fin m ⊕ Fin r)) (I : Set.powersetCard (Fin d) m)
    (Z : Matrix (Fin r) (Fin d) ℂ) :
    ((Matrix.fromRows (coordinateExteriorFrame I).transpose Z).submatrix e id).det =
      boundaryCoordinatePhase h e I *
        (Z.submatrix id (ofFinEmbEquiv.symm (Set.powersetCard.compl h I))).det := by
  let s := subsetSplitEquiv h I
  let A := Matrix.fromRows (coordinateExteriorFrame I).transpose Z
  let B := Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0
    (Z.submatrix id (ofFinEmbEquiv.symm I))
    (Z.submatrix id (ofFinEmbEquiv.symm (Set.powersetCard.compl h I)))
  have hBlocks : A.submatrix id s = B := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp [A, B, s, coordinateExteriorFrame, Matrix.one_apply,
          (ofFinEmbEquiv.symm I).injective.eq_iff]
      | inr j =>
        have hne : ofFinEmbEquiv.symm I i ≠
            ofFinEmbEquiv.symm (Set.powersetCard.compl h I) j := by
          intro heq
          have hi : ofFinEmbEquiv.symm I i ∈ I := by
            rw [← mem_range_ofFinEmbEquiv_symm_iff_mem]
            exact ⟨i, rfl⟩
          have hj : ofFinEmbEquiv.symm (Set.powersetCard.compl h I) j ∈ Set.powersetCard.compl h I := by
            rw [← mem_range_ofFinEmbEquiv_symm_iff_mem]
            exact ⟨j, rfl⟩
          have hjNot : ofFinEmbEquiv.symm (Set.powersetCard.compl h I) j ∉ I :=
            Set.powersetCard.mem_compl.mp hj
          exact hjNot (heq ▸ hi)
        simp [A, B, s, coordinateExteriorFrame, Matrix.one_apply, hne]
    | inr i => cases j <;> rfl
  have hFactor : A.submatrix e id = B.submatrix e e *
      (1 : Matrix (Fin d) (Fin d) ℂ).submatrix (e.trans s) id := by
    rw [← hBlocks, Matrix.mul_submatrix_one]
    ext i j
    simp [Matrix.submatrix_apply, Function.comp_def]
  rw [hFactor, Matrix.det_mul, Matrix.det_submatrix_equiv_self,
    Matrix.det_permute, Matrix.det_one, mul_one, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  simpa only [boundaryCoordinatePhase, s] using mul_comm
    (Z.submatrix id (ofFinEmbEquiv.symm (Set.powersetCard.compl h I))).det
    ((Equiv.Perm.sign (e.trans s) : ℤ) : ℂ)

end PeriodicBands
