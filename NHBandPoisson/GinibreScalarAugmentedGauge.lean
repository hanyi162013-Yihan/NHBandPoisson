module

public import NHBandPoisson.UnitaryHaarSymmetries
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The site and edge unitary gauge preserves the augmented determinant and operator norm. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ
local notation "A" => Matrix (I ⊕ I) (I ⊕ I) ℂ

def ginibreScalarAugmentedOperator (B Θ K : M) (a : ℂ) : A :=
  Matrix.fromBlocks B (a • Θ) ((-star a) • Θᴴ) K

def ginibreGaugedAugmentedOperator (B Θ K U : M) (a : ℂ) : A :=
  Matrix.fromBlocks (B*Uᴴ) (a • Θ) ((-star a) • (U*Θᴴ*Uᴴ)) (U*K)

theorem ginibreGaugedAugmentedOperator_eq (B Θ K U : M) (a : ℂ) :
    ginibreGaugedAugmentedOperator B Θ K U a =
      Matrix.fromBlocks (1:M) 0 0 U * ginibreScalarAugmentedOperator B Θ K a *
        Matrix.fromBlocks Uᴴ 0 0 (1:M) := by
  simp only [ginibreGaugedAugmentedOperator,ginibreScalarAugmentedOperator,
    Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,
    add_zero,zero_add,Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul,smul_zero]

theorem det_ginibreGaugedAugmentedOperator (B Θ K : M) (u : ComplexUnitary I) (a : ℂ) :
    (ginibreGaugedAugmentedOperator B Θ K u.val a).det =
      (ginibreScalarAugmentedOperator B Θ K a).det := by
  have h : u.val*u.valᴴ=1 := Unitary.mul_star_self_of_mem u.property
  rw [ginibreGaugedAugmentedOperator_eq,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,mul_one,
    mul_right_comm,← Matrix.det_mul,h,Matrix.det_one,one_mul]

theorem l2_norm_ginibreGaugedAugmentedOperator (B Θ K : M) (u : ComplexUnitary I) (a : ℂ) :
    ‖ginibreGaugedAugmentedOperator B Θ K u.val a‖ =
      ‖ginibreScalarAugmentedOperator B Θ K a‖ := by
  have hU : u.val*u.valᴴ=1 := Unitary.mul_star_self_of_mem u.property
  have hU' : u.valᴴ*u.val=1 := Unitary.star_mul_self_of_mem u.property
  let L : A := Matrix.fromBlocks (1:M) 0 0 u.val
  let R : A := Matrix.fromBlocks u.valᴴ 0 0 (1:M)
  have hL : L∈Matrix.unitaryGroup (I ⊕ I) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change Lᴴ*L=1
    simp [L,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_one,hU']
  have hR : R∈Matrix.unitaryGroup (I ⊕ I) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change Rᴴ*R=1
    simp [R,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_one,hU]
  rw [ginibreGaugedAugmentedOperator_eq]
  change ‖L*ginibreScalarAugmentedOperator B Θ K a*R‖=_
  rw [CStarRing.norm_mul_mem_unitary _ hR,
    CStarRing.norm_coe_unitary_mul (⟨L,hL⟩ : ComplexUnitary (I ⊕ I))]

end NHBandPoisson
