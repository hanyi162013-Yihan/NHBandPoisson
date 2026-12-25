module

public import NHBandPoisson.GinibreCayleyMetricBounds
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Complexifying the real Hermitian coordinates provides holomorphic coordinates for arbitrary matrices. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "X" => F × F → ℂ

/-- The complex-linear extension of the real diagonal, upper-real, and lower-imaginary coordinates. -/
def ginibreComplexHermitianMatrix (x : X) : M :=
  Matrix.of (fun i j ↦ if i=j then x (i,i)
    else if i < j then x (i,j)+Complex.I*x (j,i)
    else x (j,i)-Complex.I*x (i,j))

def ginibreComplexHermitianReadout (A : M) : X :=
  fun a ↦ if a.1=a.2 then A a.1 a.1
    else if a.1 < a.2 then (A a.1 a.2+A a.2 a.1)/2
    else (A a.2 a.1-A a.1 a.2)/(2*Complex.I)

@[simp] theorem ginibreComplexHermitianMatrix_diag (x : X) (i : F) :
    ginibreComplexHermitianMatrix x i i = x (i,i) := by
  simp [ginibreComplexHermitianMatrix]

theorem ginibreComplexHermitianMatrix_above (x : X) {i j : F} (h : i < j) :
    ginibreComplexHermitianMatrix x i j = x (i,j)+Complex.I*x (j,i) := by
  simp [ginibreComplexHermitianMatrix,h,h.ne]

theorem ginibreComplexHermitianMatrix_below (x : X) {i j : F} (h : j < i) :
    ginibreComplexHermitianMatrix x i j = x (j,i)-Complex.I*x (i,j) := by
  simp [ginibreComplexHermitianMatrix,h.ne',not_lt_of_gt h]

theorem ginibreComplexHermitianMatrix_readout (A : M) :
    ginibreComplexHermitianMatrix (ginibreComplexHermitianReadout A) = A := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ginibreComplexHermitianMatrix_above _ h]
    simp only [ginibreComplexHermitianReadout,h.ne,h.ne',h,not_lt_of_gt h,ite_false,ite_true]
    field_simp [Complex.I_ne_zero]
    ring
  · simp [ginibreComplexHermitianReadout]
  · rw [ginibreComplexHermitianMatrix_below _ h]
    simp only [ginibreComplexHermitianReadout,h.ne,h.ne',h,not_lt_of_gt h,ite_false,ite_true]
    field_simp [Complex.I_ne_zero]
    ring

theorem ginibreComplexHermitianReadout_matrix (x : X) :
    ginibreComplexHermitianReadout (ginibreComplexHermitianMatrix x) = x := by
  funext a
  obtain ⟨i,j⟩ := a
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [ginibreComplexHermitianReadout,h.ne,h,ite_false,ite_true,
      ginibreComplexHermitianMatrix_above _ h,ginibreComplexHermitianMatrix_below _ h]
    ring
  · simp [ginibreComplexHermitianReadout]
  · simp only [ginibreComplexHermitianReadout,h.ne',not_lt_of_gt h,ite_false,
      ginibreComplexHermitianMatrix_above _ h,ginibreComplexHermitianMatrix_below _ h]
    field_simp [Complex.I_ne_zero]
    ring

theorem ginibreComplexHermitianMatrix_real (x : F × F → ℝ) :
    ginibreComplexHermitianMatrix (fun a ↦ (x a:ℂ)) = ginibreHermitianRealCoordinates x := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ginibreComplexHermitianMatrix_above _ h,ginibreHermitianRealCoordinates,
      hermitianMatrixOfCoordinates_above _ h]
  · simp [ginibreHermitianRealCoordinates]
  · rw [ginibreComplexHermitianMatrix_below _ h,ginibreHermitianRealCoordinates,
      hermitianMatrixOfCoordinates_below _ h,map_add,map_mul,Complex.conj_I,Complex.conj_ofReal,
      Complex.conj_ofReal,neg_mul,sub_eq_add_neg]

def ginibreComplexHermitianMatrixLinear (k : ℕ) : (Fin k × Fin k → ℂ) →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ where
  toFun := ginibreComplexHermitianMatrix
  map_add' x y := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [ginibreComplexHermitianMatrix_above _ h,Pi.add_apply,Matrix.add_apply]
      ring
    · simp
    · simp only [ginibreComplexHermitianMatrix_below _ h,Pi.add_apply,Matrix.add_apply]
      ring
  map_smul' c x := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [ginibreComplexHermitianMatrix_above _ h,Pi.smul_apply,Matrix.smul_apply,
        smul_eq_mul,RingHom.id_apply]
      ring
    · simp
    · simp only [ginibreComplexHermitianMatrix_below _ h,Pi.smul_apply,Matrix.smul_apply,
        smul_eq_mul,RingHom.id_apply]
      ring

theorem differentiable_ginibreComplexHermitianMatrix :
    Differentiable ℂ (ginibreComplexHermitianMatrix (k:=k)) :=
  (ginibreComplexHermitianMatrixLinear k).toContinuousLinearMap.differentiable

theorem norm_ginibreComplexHermitianReadout_le (A : M) :
    ‖ginibreComplexHermitianReadout A‖ ≤ ‖A‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  rintro ⟨i,j⟩
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [ginibreComplexHermitianReadout,h.ne,h,ite_false,ite_true,norm_div,Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num)).mpr
    exact (norm_add_le _ _).trans (by
      have h₁ := Matrix.norm_entry_le_entrywise_sup_norm A (i:=i) (j:=j)
      have h₂ := Matrix.norm_entry_le_entrywise_sup_norm A (i:=j) (j:=i)
      linarith)
  · simpa only [ginibreComplexHermitianReadout,ite_true] using
      Matrix.norm_entry_le_entrywise_sup_norm A (i:=i) (j:=i)
  · simp only [ginibreComplexHermitianReadout,h.ne',not_lt_of_gt h,ite_false,norm_div,norm_mul,
      Complex.norm_ofNat,Complex.norm_I,mul_one]
    apply (div_le_iff₀ (by norm_num)).mpr
    exact (norm_sub_le _ _).trans (by
      have h₁ := Matrix.norm_entry_le_entrywise_sup_norm A (i:=i) (j:=j)
      have h₂ := Matrix.norm_entry_le_entrywise_sup_norm A (i:=j) (j:=i)
      linarith)

end NHBandPoisson
