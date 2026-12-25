module

public import NHBandPoisson.GinibreSpecialCompressionFactor
public import NHBandPoisson.GinibreScalarAugmentedGauge
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Jacobi's identity in paired site and edge frames. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def ginibrePairedFrameOrder (I J : Type*) : ((I ⊕ I) ⊕ (J ⊕ J)) ≃ ((I ⊕ J) ⊕ (I ⊕ J)) where
  toFun
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr i) => .inr (.inl i)
    | .inr (.inl j) => .inl (.inr j)
    | .inr (.inr j) => .inr (.inr j)
  invFun
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr j) => .inr (.inl j)
    | .inr (.inl i) => .inl (.inr i)
    | .inr (.inr j) => .inr (.inr j)
  left_inv := by rintro ((i|i)|(j|j)) <;> rfl
  right_inv := by rintro ((i|j)|(i|j)) <;> rfl

local notation "A" => (I ⊕ J)
local notation "M" => Matrix A A ℂ

theorem det_ginibreJacobi_fromCols
    (A₀ : Matrix (I ⊕ J) (I ⊕ J) ℂ) (P : Matrix (I ⊕ J) I ℂ)
    (W : Matrix (I ⊕ J) J ℂ) (h : Matrix.fromCols P W∈Matrix.unitaryGroup (I ⊕ J) ℂ)
    (hA : IsUnit A₀.det) :
    (Pᴴ*A₀*P).det=A₀.det*(Wᴴ*A₀⁻¹*W).det := by
  let u : ComplexUnitary (I ⊕ J) := ⟨Matrix.fromCols P W,h⟩
  have hB (B : Matrix (I ⊕ J) (I ⊕ J) ℂ) :
      u.valᴴ*B*u.val=Matrix.fromBlocks (Pᴴ*B*P) (Pᴴ*B*W) (Wᴴ*B*P) (Wᴴ*B*W) := by
    change (Matrix.fromCols P W)ᴴ*B*Matrix.fromCols P W=_
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromRows_mul,
      Matrix.fromRows_mul_fromCols]
  have hh := det_toBlocks₁₁_unitaryCompression A₀ u hA
  rw [hB,hB] at hh
  exact hh

theorem det_ginibrePairedJacobi
    (T : Matrix (A ⊕ A) (A ⊕ A) ℂ)
    (Q Y : Matrix A I ℂ) (V W : Matrix A J ℂ)
    (hQV : Matrix.fromCols Q V∈Matrix.unitaryGroup A ℂ)
    (hYW : Matrix.fromCols Y W∈Matrix.unitaryGroup A ℂ) (hT : IsUnit T.det) :
    let B := Matrix.fromBlocks Q 0 0 Y
    let C := Matrix.fromBlocks V 0 0 W
    (Bᴴ*T*B).det=T.det*(Cᴴ*T⁻¹*C).det := by
  let B : Matrix (A ⊕ A) (I ⊕ I) ℂ := Matrix.fromBlocks Q 0 0 Y
  let C : Matrix (A ⊕ A) (J ⊕ J) ℂ := Matrix.fromBlocks V 0 0 W
  let S := ((I ⊕ I) ⊕ (J ⊕ J))
  let e := ginibrePairedFrameOrder I J
  let U : Matrix (A ⊕ A) (A ⊕ A) ℂ :=
    Matrix.fromBlocks (Matrix.fromCols Q V) 0 0 (Matrix.fromCols Y W)
  let U' : Matrix S S ℂ := U.submatrix e e
  let T' : Matrix S S ℂ := T.submatrix e e
  let B' : Matrix S (I ⊕ I) ℂ := B.submatrix e id
  let C' : Matrix S (J ⊕ J) ℂ := C.submatrix e id
  have hB : Matrix.fromCols B' C'=U' := by
    ext ((i|j)|(i|j)) ((x|x)|(y|y)) <;> rfl
  have hU : Uᴴ*U=1 := by
    have hL : (Matrix.fromCols Q V)ᴴ*Matrix.fromCols Q V=1 :=
      Unitary.star_mul_self_of_mem hQV
    have hR : (Matrix.fromCols Y W)ᴴ*Matrix.fromCols Y W=1 :=
      Unitary.star_mul_self_of_mem hYW
    simp [U,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one,hL,hR]
  have hU' : Matrix.fromCols B' C'∈Matrix.unitaryGroup S ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (Matrix.fromCols B' C')ᴴ*Matrix.fromCols B' C'=1
    rw [hB]
    simp only [U',Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,hU,Matrix.submatrix_one_equiv]
  have hT' : IsUnit T'.det := by
    simpa only [T',Matrix.det_submatrix_equiv_self] using hT
  obtain h := det_ginibreJacobi_fromCols T' B' C' hU' hT'
  simpa only [B',C',T',Matrix.inv_submatrix_equiv,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id,Matrix.det_submatrix_equiv_self] using h

theorem det_ginibreSpecialSiteJacobi
    (B Θ K D : M) (a : ℂ) (Q Y : Matrix A I ℂ) (V W : Matrix A J ℂ)
    (hQV : Matrix.fromCols Q V∈Matrix.unitaryGroup A ℂ)
    (hYW : Matrix.fromCols Y W∈Matrix.unitaryGroup A ℂ)
    (hRan : D*Q=Y*(Yᴴ*D*Q))
    (hA : IsUnit (ginibreScalarAugmentedOperator B Θ K a).det) :
    let T := ginibreScalarAugmentedOperator B Θ K a
    let C := Matrix.fromBlocks V 0 0 W
    (ginibreSpecialSiteCompressed B Θ K D a Q).det =
      (‖(Yᴴ*D*Q).det‖^2:ℝ) • (T.det*(Cᴴ*T⁻¹*C).det) := by
  let T := ginibreScalarAugmentedOperator B Θ K a
  let P : Matrix (A ⊕ A) (I ⊕ I) ℂ := Matrix.fromBlocks Q 0 0 Y
  have hP : ginibreSpecialSiteEdgeCompressed B Θ K a Q Y=Pᴴ*T*P := by
    simp only [ginibreSpecialSiteEdgeCompressed,P,T,ginibreScalarAugmentedOperator,
      Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.conjTranspose_zero,
      Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_smul,Matrix.smul_mul,smul_zero,zero_add,add_zero]
  rw [det_ginibreSpecialSiteCompressed B Θ K D a Q Y hRan,hP]
  exact congrArg ((‖(Yᴴ*D*Q).det‖^2:ℝ) • ·) (det_ginibrePairedJacobi T Q Y V W hQV hYW hA)

end NHBandPoisson
