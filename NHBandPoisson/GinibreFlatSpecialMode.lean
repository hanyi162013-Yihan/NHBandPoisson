module

public import NHBandPoisson.GinibreCycleNormalizingFactors
public import NHBandPoisson.UnitaryHaarSymmetries
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The unitary flavor cancels from the flat special determinant on each Fourier mode. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

theorem det_ginibreUnitaryScalarBlocks (u : ComplexUnitary I) (t b c d : ℂ) (ht : t≠0) :
    (Matrix.fromBlocks (t • u.val) (b • (1:M)) (c • (1:M)) (d • u.valᴴ)).det =
      (t*d-b*c)^(Fintype.card I) := by
  let A : M := t • u.val
  let X : M := t⁻¹ • u.valᴴ
  have hU : u.valᴴ*u.val=1 := Unitary.star_mul_self_of_mem u.property
  have hX : X*A=1 := by
    unfold X A
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ ht,one_smul,hU]
  let : Invertible A := invertibleOfLeftInverse A X hX
  have hInv : ⅟A=X := invOf_eq_left_inv hX
  have hS : d • u.valᴴ-(c • (1:M))*X*(b • (1:M))=(d-c*t⁻¹*b) • u.valᴴ := by
    simp only [X,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,smul_smul,← sub_smul]
    congr 1
    ring
  have hDet : u.val.det*(u.valᴴ).det=1 := by
    rw [mul_comm,← Matrix.det_mul,hU,Matrix.det_one]
  change (Matrix.fromBlocks A (b • (1:M)) (c • (1:M)) (d • u.valᴴ)).det=_
  rw [Matrix.det_fromBlocks₁₁,hInv,hS,show A=t • u.val from rfl,Matrix.det_smul,Matrix.det_smul]
  calc
    _ = (t*(d-c*t⁻¹*b))^(Fintype.card I)*(u.val.det*(u.valᴴ).det) := by rw [mul_pow]; ring
    _ = _ := by
      rw [hDet,mul_one]
      congr 1
      field_simp

def ginibreFlatSpecialMode (a : ℂ) (eigenvalue : ℝ) (u : ComplexUnitary I) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks
    (((1-‖a‖^2:ℝ):ℂ) • u.val)
    ((a*(1-(eigenvalue:ℂ))) • (1:M))
    ((-(star a)*(1-(eigenvalue:ℂ))) • (1:M))
    (((1-eigenvalue^2:ℝ):ℂ) • u.valᴴ)

theorem det_ginibreFlatSpecialMode (a : ℂ) (eigenvalue : ℝ) (u : ComplexUnitary I) (ha : ‖a‖^2<1) :
    (ginibreFlatSpecialMode a eigenvalue u).det =
      (((1-eigenvalue)*(1+(1-2*‖a‖^2)*eigenvalue):ℝ):ℂ)^(Fintype.card I) := by
  unfold ginibreFlatSpecialMode
  rw [det_ginibreUnitaryScalarBlocks _ _ _ _ _
    (Complex.ofReal_ne_zero.mpr (sub_pos.mpr ha).ne')]
  congr 1
  have h : a*star a=(‖a‖^2:ℝ) := by rw [Complex.star_def,Complex.mul_conj,Complex.sq_norm]
  push_cast
  have h' : a*(1-(eigenvalue:ℂ))*(-star a*(1-(eigenvalue:ℂ)))=-(a*star a)*(1-(eigenvalue:ℂ))^2 := by ring
  rw [h',h]
  push_cast
  ring

theorem prod_det_ginibreFlatSpecialNonconstantModes (a : ℂ) (u : ComplexUnitary I)
    (ha : ‖a‖^2<1) (l : ℕ) :
    (∏ j ∈ Finset.range l, (ginibreFlatSpecialMode a (cycleAveragingFourierValue (l+1) (j+1)) u).det) =
      (∏ j ∈ Finset.range l,
        (((1-cycleAveragingFourierValue (l+1) (j+1))*
          (1+(1-2*‖a‖^2)*cycleAveragingFourierValue (l+1) (j+1)):ℝ):ℂ))^(Fintype.card I) := by
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  exact det_ginibreFlatSpecialMode a _ u ha

end NHBandPoisson
