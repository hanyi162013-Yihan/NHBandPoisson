module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Complex.Norm

/-! # The complex Hadamard row bound from Gram--Schmidt

This determinant bound will control complementary-minor formulas without
introducing a factorial cost in the block width.
-/

@[expose] public section
noncomputable section
open Matrix Module
open scoped BigOperators ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem orthonormal_basis_det_bound {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (b : OrthonormalBasis (Fin n) ℂ E) (v : Fin n → E) :
    ‖b.toBasis.det v‖ ≤ ∏ i, ‖v i‖ := by
  have hDim : finrank ℂ E = Fintype.card (Fin n) := finrank_eq_card_basis b.toBasis
  let g := InnerProductSpace.gramSchmidtOrthonormalBasis hDim v
  have hChange : b.toBasis.det v = b.toBasis.det g * g.toBasis.det v := by
    have h := congrArg (fun φ : AlternatingMap ℂ E ℂ (Fin n) => φ v)
      (b.toBasis.det.eq_smul_basis_det g.toBasis)
    simpa only [AlternatingMap.smul_apply, smul_eq_mul, OrthonormalBasis.coe_toBasis] using h
  have hGram : g.toBasis.det v = ∏ i, ⟪g i, v i⟫ :=
    InnerProductSpace.gramSchmidtOrthonormalBasis_det hDim v
  rw [hChange, norm_mul, b.det_to_matrix_orthonormalBasis g, one_mul, hGram, norm_prod]
  apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
  intro i _
  simpa only [g.norm_eq_one i, one_mul] using norm_inner_le_norm (g i) (v i)

def complexRowRadius {n m : Type*} [Fintype m] (A : Matrix n m ℂ) (i : n) : ℝ :=
  Real.sqrt (∑ j, ‖A i j‖ ^ 2)

theorem complexRowRadius_nonneg {n m : Type*} [Fintype m] (A : Matrix n m ℂ) (i : n) :
    0 ≤ complexRowRadius A i := Real.sqrt_nonneg _

theorem complex_matrix_hadamard_row_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.det‖ ≤ ∏ i, complexRowRadius A i := by
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  let v : Fin n → EuclideanSpace ℂ (Fin n) := fun i => WithLp.toLp 2 (A i)
  have hMatrix : b.toBasis.toMatrix v = A.transpose := by
    ext i j
    change b.repr (v j) i = A j i
    rfl
  have hDet : b.toBasis.det v = A.det := by
    rw [Module.Basis.det_apply, hMatrix, Matrix.det_transpose]
  have h := orthonormal_basis_det_bound b v
  rw [hDet] at h
  simpa only [v, EuclideanSpace.norm_eq, complexRowRadius] using h

end PeriodicBands
