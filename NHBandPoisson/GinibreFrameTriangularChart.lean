module

public import NHBandPoisson.GinibreFramePrefixWeightDiagonal
public import NHBandPoisson.HermitianMatrixCongruence

/-! The Cholesky increment chart in log-diagonal and row shear coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k
local notation "M" => Matrix I I ℂ
local notation "X" => HermitianMatrixCoordinates k

def ginibreFrameShear (x : X) : M :=
  Matrix.of fun i j ↦ if h : j < i then conj (x.2 ⟨j,i,h⟩) else 0

def ginibreFrameDiagonal (x : X) : M :=
  Matrix.diagonal fun i ↦ Complex.ofReal (Real.exp (x.1 i/2))

def ginibreFrameTriangular (x : X) : M :=
  ((1:M)-ginibreFrameShear x)⁻¹*ginibreFrameDiagonal x

theorem ginibreFrameShear_lower (x : X) : (ginibreFrameShear x).IsLowerTriangular := by
  intro i j h
  have hij : i < j := h
  simp [ginibreFrameShear,not_lt_of_ge hij.le]

@[simp] theorem ginibreFrameShear_diag (x : X) (i : I) : ginibreFrameShear x i i=0 := by
  simp [ginibreFrameShear]

theorem det_one_sub_ginibreFrameShear (x : X) : ((1:M)-ginibreFrameShear x).det=1 := by
  have hT : ((1:M)-ginibreFrameShear x).IsLowerTriangular :=
    Matrix.blockTriangular_one.sub (ginibreFrameShear_lower x)
  rw [Matrix.det_of_isLowerTriangular _ hT]
  simp [Matrix.sub_apply]

theorem one_sub_ginibreFrameShear_mul_triangular (x : X) :
    ((1:M)-ginibreFrameShear x)*ginibreFrameTriangular x=ginibreFrameDiagonal x := by
  rw [ginibreFrameTriangular,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (by
    rw [det_one_sub_ginibreFrameShear]; exact isUnit_one),Matrix.one_mul]

theorem ginibreFrameTriangular_apply_below (x : X) {i j : I} (h : j < i) :
    ginibreFrameTriangular x i j=∑ b, ginibreFrameShear x i b*ginibreFrameTriangular x b j := by
  have e := congrArg (fun A : M ↦ A i j) (one_sub_ginibreFrameShear_mul_triangular x)
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,ginibreFrameDiagonal,
    Matrix.diagonal_apply_ne _ h.ne',Matrix.mul_apply] at e
  exact sub_eq_zero.mp e

theorem ginibreFrameTriangular_lower (x : X) : (ginibreFrameTriangular x).IsLowerTriangular := by
  let A := (1:M)-ginibreFrameShear x
  have hT : A.IsLowerTriangular := Matrix.blockTriangular_one.sub (ginibreFrameShear_lower x)
  have hA : IsUnit A.det := by change IsUnit (((1:M)-ginibreFrameShear x).det); simp [det_one_sub_ginibreFrameShear]
  let _ : Invertible A := ((Matrix.isUnit_iff_isUnit_det A).mpr hA).invertible
  exact (Matrix.blockTriangular_inv_of_blockTriangular hT).mul (Matrix.blockTriangular_diagonal _)

theorem ginibreFrameTriangular_diag (x : X) (i : I) :
    ginibreFrameTriangular x i i = Complex.ofReal (Real.exp (x.1 i/2)) := by
  have h := congrArg (fun A : M ↦ A i i) (one_sub_ginibreFrameShear_mul_triangular x)
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,ginibreFrameDiagonal,
    Matrix.diagonal_apply_eq,Matrix.mul_apply] at h
  have hZero : (∑ b, ginibreFrameShear x i b * ginibreFrameTriangular x b i)=0 := by
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : b < i
    · rw [ginibreFrameTriangular_lower x hb,mul_zero]
    · simp [ginibreFrameShear,hb]
  rwa [hZero,sub_zero] at h

theorem isUnit_ginibreFrameTriangular (x : X) : IsUnit (ginibreFrameTriangular x) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [Matrix.det_of_isLowerTriangular _ (ginibreFrameTriangular_lower x)]
  apply isUnit_iff_ne_zero.mpr
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
    rw [ginibreFrameTriangular_diag]
    exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)

def ginibreFrameLinearPart (x : X) : M :=
  ginibreFrameShear x + Matrix.diagonal (fun i ↦ Complex.ofReal (x.1 i/2))

theorem ginibreFrameLinearPart_add_conjTranspose (x : X) :
    ginibreFrameLinearPart x+(ginibreFrameLinearPart x)ᴴ=hermitianMatrixOfCoordinates x := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [hermitianMatrixOfCoordinates_above x h]
    simp [ginibreFrameLinearPart,ginibreFrameShear,Matrix.conjTranspose_apply,
      not_lt_of_ge h.le,h,h.ne]
  · simp [ginibreFrameLinearPart,Matrix.conjTranspose_apply]
  · rw [hermitianMatrixOfCoordinates_below x h]
    simp [ginibreFrameLinearPart,ginibreFrameShear,Matrix.conjTranspose_apply,
      not_lt_of_ge h.le,h,h.ne']

end NHBandPoisson
