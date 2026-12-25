module

public import NHBandPoisson.GinibreBorderedDeterminantBound
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Determinants in orthonormal kernel and cokernel frames. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "A" => I ⊕ J
local notation "M" => Matrix A A ℂ

theorem norm_det_ginibreUnitaryTwoSided
    (B : M) (u t : ComplexUnitary A) : ‖(t.valᴴ*B*u.val).det‖=‖B.det‖ := by
  simp only [Matrix.det_mul,Matrix.det_conjTranspose,norm_mul,Complex.star_def,Complex.norm_conj,
    norm_det_complexUnitary_eq_one,one_mul,mul_one]

theorem ginibreFrameGram
    (Q : Matrix A I ℂ) (V : Matrix A J ℂ)
    (h : Matrix.fromCols Q V∈Matrix.unitaryGroup A ℂ) :
    Vᴴ*Q=0 ∧ Vᴴ*V=1 ∧ Qᴴ*V=0 := by
  have hh : (Matrix.fromCols Q V)ᴴ*(Matrix.fromCols Q V)=1 :=
    Unitary.star_mul_self_of_mem h
  rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.fromRows_mul_fromCols,← Matrix.fromBlocks_one,Matrix.fromBlocks_inj] at hh
  exact ⟨hh.2.2.1,hh.2.2.2,hh.2.1⟩

theorem norm_det_ginibreKernelFrameCompletion
    (D : M) (Q Y : Matrix A I ℂ) (V W : Matrix A J ℂ)
    (hQV : Matrix.fromCols Q V∈Matrix.unitaryGroup A ℂ)
    (hYW : Matrix.fromCols Y W∈Matrix.unitaryGroup A ℂ)
    (hV : D*V=0) (hW : Wᴴ*D=0) :
    ‖(D+W*Vᴴ).det‖=‖(Yᴴ*D*Q).det‖ := by
  let u : ComplexUnitary A := ⟨Matrix.fromCols Q V,hQV⟩
  let t : ComplexUnitary A := ⟨Matrix.fromCols Y W,hYW⟩
  obtain ⟨hVQ,hVV,_⟩ := ginibreFrameGram Q V hQV
  obtain ⟨_,hWW,hYW'⟩ := ginibreFrameGram Y W hYW
  have hsplit : t.valᴴ*(D+W*Vᴴ)*u.val = Matrix.fromBlocks (Yᴴ*D*Q) 0 0 1 := by
    change (Matrix.fromCols Y W)ᴴ*(D+W*Vᴴ)*Matrix.fromCols Q V=_
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.fromRows_mul,Matrix.fromRows_mul_fromCols]
    simp only [Matrix.mul_add,← Matrix.mul_assoc,hW,hYW',hWW,
      Matrix.zero_mul,add_zero,zero_add,Matrix.one_mul,hVQ,hVV,
      Matrix.mul_assoc Yᴴ D V,hV,Matrix.mul_zero]
  rw [← norm_det_ginibreUnitaryTwoSided (D+W*Vᴴ) u t,hsplit,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]

theorem det_ginibreSplitRankUpdate
    (G : Matrix I I ℂ) (X : Matrix A J ℂ) (Z : Matrix I J ℂ)
    (Y : Matrix J I ℂ) (C : Matrix J J ℂ)
    (hX : X=Matrix.fromRows Z C) :
    (Matrix.fromBlocks G (0:Matrix I J ℂ) (0:Matrix J I ℂ) (0:Matrix J J ℂ)+
      X*Matrix.fromCols Y (1:Matrix J J ℂ)).det = G.det*C.det := by
  have h := Matrix.fromBlocks_multiply G Z (0:Matrix J I ℂ) C
    (1:Matrix I I ℂ) (0:Matrix I J ℂ) Y (1:Matrix J J ℂ)
  rw [hX,Matrix.fromRows_mul_fromCols,Matrix.fromBlocks_add]
  simpa [Matrix.det_mul,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fromBlocks_zero₁₂] using
    (congrArg Matrix.det h).symm

theorem ginibreKernel_of_split_conjugate
    (G : M) (g : Matrix I I ℂ) (q : Matrix A I ℂ) (v : Matrix A J ℂ)
    (h : Matrix.fromCols q v∈Matrix.unitaryGroup A ℂ)
    (hG : (Matrix.fromCols q v)ᴴ*G*Matrix.fromCols q v=Matrix.fromBlocks g 0 0 0) :
    G*v=0 ∧ vᴴ*G=0 := by
  let U := Matrix.fromCols q v
  let E : M := Matrix.fromBlocks g 0 0 0
  let P : Matrix A J ℂ := Matrix.fromRows 0 1
  let T : Matrix J A ℂ := Matrix.fromCols 0 1
  have hU : U*Uᴴ=1 := Unitary.mul_star_self_of_mem h
  obtain ⟨hVq,hVv,hqV⟩ := ginibreFrameGram q v h
  have hUV : Uᴴ*v=P := by
    simp [U,P,Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,hqV,hVv]
  have hVU : vᴴ*U=T := by simp [U,T,hVq,hVv]
  have hRight : E*P=0 := by
    unfold E P
    rw [← Matrix.fromRows_fromCols_eq_fromBlocks]
    simp [Matrix.fromCols_mul_fromRows]
  have hLeft : T*E=0 := by
    unfold T E
    rw [← Matrix.fromCols_fromRows_eq_fromBlocks]
    simp [Matrix.fromCols_mul_fromRows]
  have hE : G=U*E*Uᴴ := by
    calc
      G = (U*Uᴴ)*G*(U*Uᴴ) := by rw [hU,Matrix.one_mul,Matrix.mul_one]
      _ = U*(Uᴴ*G*U)*Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U*E*Uᴴ := by rw [show Uᴴ*G*U=E from hG]
  constructor
  · rw [hE,Matrix.mul_assoc (U*E) Uᴴ v,hUV,Matrix.mul_assoc U E P,hRight,Matrix.mul_zero]
  · rw [hE,← Matrix.mul_assoc vᴴ (U*E) Uᴴ,← Matrix.mul_assoc vᴴ U E,
      hVU,hLeft,Matrix.zero_mul]

theorem norm_det_ginibreRankCompletionInBasis
    (G : M) (g : Matrix I I ℂ) (q : Matrix A I ℂ) (v X : Matrix A J ℂ)
    (Y : Matrix J A ℂ) (h : Matrix.fromCols q v∈Matrix.unitaryGroup A ℂ)
    (hG : (Matrix.fromCols q v)ᴴ*G*Matrix.fromCols q v = Matrix.fromBlocks g 0 0 0)
    (hY : Y*v=1) :
    ‖(G+X*Y).det‖=‖g.det‖*‖(vᴴ*X).det‖ := by
  let u : ComplexUnitary A := ⟨Matrix.fromCols q v,h⟩
  have hX : u.valᴴ*X=Matrix.fromRows (qᴴ*X) (vᴴ*X) := by
    change (Matrix.fromCols q v)ᴴ*X=_
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromRows_mul]
  have hYU : Y*u.val=Matrix.fromCols (Y*q) (1:Matrix J J ℂ) := by
    change Y*Matrix.fromCols q v=_
    rw [Matrix.mul_fromCols,hY]
  have hdet := det_ginibreSplitRankUpdate g (u.valᴴ*X) (qᴴ*X) (Y*q) (vᴴ*X) hX
  rw [← norm_det_ginibreUnitaryTwoSided (G+X*Y) u u]
  have hb : u.valᴴ*(G+X*Y)*u.val = u.valᴴ*G*u.val+(u.valᴴ*X)*(Y*u.val) := by
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  rw [hb,show u.valᴴ*G*u.val=Matrix.fromBlocks g 0 0 0 from hG,hYU,hdet,norm_mul]

end NHBandPoisson
