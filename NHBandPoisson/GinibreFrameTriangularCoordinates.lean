module

public import NHBandPoisson.GinibreFrameTriangularChart

/-! The triangular increment coordinates and their explicit inverse. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k
local notation "M" => Matrix I I ℂ
local notation "X" => HermitianMatrixCoordinates k

def ginibreFrameCoordinatesOfTriangular (A : M) : X :=
  let D := Matrix.diagonal (fun i ↦ A i i)
  let S := (1:M)-D*A⁻¹
  (fun i ↦ 2*Real.log (A i i).re,fun p ↦ conj (S p.2.val p.1))

private theorem diag_ginibreFrameCoordinates (A : M) (h : ∀ i, 0<A i i) :
    ginibreFrameDiagonal (ginibreFrameCoordinatesOfTriangular A)=Matrix.diagonal (fun i ↦ A i i) := by
  unfold ginibreFrameDiagonal
  congr 1
  funext i
  change Complex.ofReal (Real.exp (2*Real.log (A i i).re/2))=A i i
  have hA := Complex.pos_iff.mp (h i)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0),Real.exp_log hA.1]
  exact Complex.ext rfl hA.2

theorem ginibreFrameTriangular_coordinates (A : M) (hA : A.IsLowerTriangular) (hPos : ∀ i, 0<A i i) :
    ginibreFrameTriangular (ginibreFrameCoordinatesOfTriangular A)=A := by
  let x := ginibreFrameCoordinatesOfTriangular A
  let D := Matrix.diagonal (fun i ↦ A i i)
  let C := D*A⁻¹
  let S := (1:M)-C
  have hU : IsUnit A.det := by
    rw [Matrix.det_of_isLowerTriangular A hA]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hPos i).ne')
  let _ : Invertible A := ((Matrix.isUnit_iff_isUnit_det A).mpr hU).invertible
  have hInv : A⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hA
  have hD : D.IsLowerTriangular := Matrix.blockTriangular_diagonal _
  have hCM : C.IsLowerTriangular := hD.mul hInv
  have hSM : S.IsLowerTriangular := Matrix.blockTriangular_one.sub hCM
  have hDiag (i : I) : S i i=0 := by
    change ((1:M)-D*A⁻¹) i i=0
    rw [Matrix.sub_apply,Matrix.one_apply_eq,Matrix.diagonal_mul,
      ← ginibreLowerTriangular_mul_diag A A⁻¹ hA hInv,Matrix.mul_nonsing_inv A hU,
      Matrix.one_apply_eq,sub_self]
  have hS : ginibreFrameShear x = S := by
    ext i j
    rcases lt_trichotomy j i with h | rfl | h
    · change (if h' : j < i then conj (x.2 ⟨j,i,h'⟩) else 0)=S i j
      rw [dite_eq_left h]
      change conj (conj (S i j))=S i j
      exact Complex.conj_conj _
    · rw [ginibreFrameShear_diag,hDiag]
    · rw [ginibreFrameShear_lower x h,hSM h]
  have hEq : (1:M)-ginibreFrameShear x=C := by rw [hS]; unfold S; abel
  have hC : IsUnit C.det := by rw [← hEq,det_one_sub_ginibreFrameShear]; exact isUnit_one
  have hM : C*A=D := by
    unfold C
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul A hU,Matrix.mul_one]
  change (((1:M)-ginibreFrameShear x)⁻¹)*ginibreFrameDiagonal x=A
  rw [hEq,diag_ginibreFrameCoordinates A hPos]
  change C⁻¹*D=A
  rw [← hM,← Matrix.mul_assoc,Matrix.nonsing_inv_mul C hC,Matrix.one_mul]

theorem ginibreFrameCoordinatesOfTriangular_triangular (x : X) :
    ginibreFrameCoordinatesOfTriangular (ginibreFrameTriangular x)=x := by
  let A := ginibreFrameTriangular x
  let N := ginibreFrameShear x
  have hU : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_ginibreFrameTriangular _)
  have hD : Matrix.diagonal (fun i ↦ A i i)=ginibreFrameDiagonal x := by
    unfold A ginibreFrameDiagonal
    simp only [ginibreFrameTriangular_diag]
  have hE : (1:M)-Matrix.diagonal (fun i ↦ A i i)*A⁻¹=N := by
    rw [hD,← one_sub_ginibreFrameShear_mul_triangular x,Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A hU,Matrix.mul_one]
    change (1:M)-(1-N)=N
    abel
  apply Prod.ext
  · funext i
    change 2*Real.log (A i i).re=x.1 i
    rw [show A i i=Complex.ofReal (Real.exp (x.1 i/2)) from ginibreFrameTriangular_diag _ _,
      Complex.ofReal_re,Real.log_exp]
    ring
  · funext p
    change conj (((1:M)-Matrix.diagonal (fun i ↦ A i i)*A⁻¹) p.2.val p.1)=x.2 p
    rw [hE]
    change conj (if h : p.1 < p.2.val then conj (x.2 ⟨p.1,p.2.val,h⟩) else 0)=x.2 p
    rw [dite_eq_left p.2.property,Complex.conj_conj]

theorem injective_ginibreFrameTriangular : Function.Injective (ginibreFrameTriangular (k:=k)) :=
  Function.LeftInverse.injective ginibreFrameCoordinatesOfTriangular_triangular

end NHBandPoisson
