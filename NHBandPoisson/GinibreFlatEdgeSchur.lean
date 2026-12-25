module

public import NHBandPoisson.GinibreCycleFourierUnitary
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The flat edge Schur complement has a uniform positive gap. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" n => Matrix (Fin n) (Fin n) ℂ

def ginibreFlatEdgeKernel (n : ℕ) : M n :=
  (1/3:ℝ) • (1+ginibreCycleAveragingComplex n)

def ginibreFlatEdgeTheta (n : ℕ) : M n :=
  (1/3:ℝ) • ((ginibreForwardShiftComplex n).transpose-1)

def ginibreFlatEdgeSchur (n : ℕ) (q : ℝ) : M n :=
  ginibreFlatEdgeKernel n+(q/(1-q)) •
    ((ginibreFlatEdgeTheta n)ᴴ*ginibreFlatEdgeTheta n)

private theorem ginibreForwardShiftComplex_adjoint (n : ℕ) :
    (ginibreForwardShiftComplex n)ᴴ=(ginibreForwardShiftComplex n).transpose := by
  unfold ginibreForwardShiftComplex
  rw [Matrix.conjTranspose_permMatrix,Matrix.transpose_permMatrix]

private theorem ginibreForwardShiftComplex_transpose_mul (n : ℕ) :
    (ginibreForwardShiftComplex n).transpose*ginibreForwardShiftComplex n=1 := by
  unfold ginibreForwardShiftComplex
  rw [Matrix.transpose_permMatrix,← Matrix.permMatrix_mul,mul_inv_cancel,Matrix.permMatrix_one]

private theorem ginibreForwardShiftComplex_mul_transpose (n : ℕ) :
    ginibreForwardShiftComplex n*(ginibreForwardShiftComplex n).transpose=1 := by
  unfold ginibreForwardShiftComplex
  rw [Matrix.transpose_permMatrix,← Matrix.permMatrix_mul,inv_mul_cancel,Matrix.permMatrix_one]

private theorem ginibreCycleAveragingComplex_eq_realScale (n : ℕ) :
    ginibreCycleAveragingComplex n =
      (1/3:ℝ) • ((1:M n)+ginibreForwardShiftComplex n+(ginibreForwardShiftComplex n).transpose) := by
  unfold ginibreCycleAveragingComplex
  rw [show (1/3:ℂ)=((1/3:ℝ):ℂ) by norm_num]
  rfl

theorem l2_norm_ginibreForwardShiftComplex (l : ℕ) :
    ‖ginibreForwardShiftComplex (l+1)‖=1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (ginibreForwardShiftComplex (l+1))
  rw [ginibreForwardShiftComplex_adjoint,ginibreForwardShiftComplex_transpose_mul,
    norm_one,← pow_two] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h.symm)

theorem l2_norm_ginibreFlatEdgeTheta_le (l : ℕ) :
    ‖ginibreFlatEdgeTheta (l+1)‖≤2/3 := by
  have hT : ‖(ginibreForwardShiftComplex (l+1)).transpose‖=1 := by
    rw [← ginibreForwardShiftComplex_adjoint,Matrix.l2_opNorm_conjTranspose,
      l2_norm_ginibreForwardShiftComplex]
  unfold ginibreFlatEdgeTheta
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/3)]
  calc
    _ ≤ (1/3:ℝ)*(‖(ginibreForwardShiftComplex (l+1)).transpose‖+‖(1:M (l+1))‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ = _ := by rw [hT,norm_one]; norm_num

theorem l2_norm_ginibreCycleAveragingComplex_le (l : ℕ) :
    ‖ginibreCycleAveragingComplex (l+1)‖≤1 := by
  let T := ginibreForwardShiftComplex (l+1)
  have hT : ‖T‖=1 := l2_norm_ginibreForwardShiftComplex l
  have hT' : ‖T.transpose‖=1 := by
    change ‖(ginibreForwardShiftComplex (l+1)).transpose‖=1
    rw [← ginibreForwardShiftComplex_adjoint,Matrix.l2_opNorm_conjTranspose,hT]
  rw [ginibreCycleAveragingComplex_eq_realScale,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/3)]
  change (1/3:ℝ)*‖(1:M (l+1))+T+T.transpose‖≤1
  calc
    _ ≤ (1/3:ℝ)*(‖(1:M (l+1))+T‖+‖T.transpose‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (1/3:ℝ)*(‖(1:M (l+1))‖+‖T‖+‖T.transpose‖) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (norm_add_le _ _) _) (by norm_num)
    _ = _ := by rw [norm_one,hT,hT']; norm_num

theorem l2_norm_ginibreFlatEdgeKernel_le (l : ℕ) :
    ‖ginibreFlatEdgeKernel (l+1)‖≤2/3 := by
  rw [ginibreFlatEdgeKernel,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/3)]
  calc
    _ ≤ (1/3:ℝ)*(‖(1:M (l+1))‖+‖ginibreCycleAveragingComplex (l+1)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (1/3:ℝ)*(1+1) := by
      rw [norm_one]
      gcongr
      exact l2_norm_ginibreCycleAveragingComplex_le l
    _ = _ := by norm_num

theorem ginibreFlatEdgeTheta_gram (n : ℕ) :
    (ginibreFlatEdgeTheta n)ᴴ*ginibreFlatEdgeTheta n =
      (1/3:ℝ) • ((1:M n)-ginibreCycleAveragingComplex n) := by
  let S := ginibreForwardShiftComplex n
  have hS : Sᴴ=S.transpose := ginibreForwardShiftComplex_adjoint n
  have hST : S.transposeᴴ=S := by rw [← hS,Matrix.conjTranspose_conjTranspose]
  have hU : S*S.transpose=1 := ginibreForwardShiftComplex_mul_transpose n
  unfold ginibreFlatEdgeTheta
  rw [ginibreCycleAveragingComplex_eq_realScale]
  change ((1/3:ℝ) • (S.transpose-1))ᴴ*((1/3:ℝ) • (S.transpose-1)) =
    (1/3:ℝ) • ((1:M n)-(1/3:ℝ) • (1+S+S.transpose))
  rw [Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_sub,hST,
    Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.one_mul,hU]
  module

theorem ginibreFlatEdgeKernel_sub_gap (n : ℕ) :
    ginibreFlatEdgeKernel n-(2/9:ℝ) • (1:M n) =
      (1/9:ℝ) • (((1:M n)+ginibreForwardShiftComplex n)ᴴ*((1:M n)+ginibreForwardShiftComplex n)) := by
  let S := ginibreForwardShiftComplex n
  have hS : Sᴴ=S.transpose := ginibreForwardShiftComplex_adjoint n
  have hU : S.transpose*S=1 := ginibreForwardShiftComplex_transpose_mul n
  unfold ginibreFlatEdgeKernel
  rw [ginibreCycleAveragingComplex_eq_realScale]
  change (1/3:ℝ) • ((1:M n)+(1/3:ℝ) • (1+S+S.transpose))-(2/9:ℝ) • (1:M n) =
    (1/9:ℝ) • (((1:M n)+S)ᴴ*((1:M n)+S))
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_one,hS,Matrix.add_mul,Matrix.mul_add,
    Matrix.one_mul,Matrix.mul_one,hU]
  module

theorem posSemidef_ginibreFlatEdgeSchur_sub_gap (n : ℕ) {q : ℝ} (hq : 0≤q) (h₁ : q<1) :
    (ginibreFlatEdgeSchur n q-(2/9:ℝ) • (1:M n)).PosSemidef := by
  let S := (1:M n)+ginibreForwardShiftComplex n
  let Θ := ginibreFlatEdgeTheta n
  have h : (ginibreFlatEdgeKernel n-(2/9:ℝ) • (1:M n)).PosSemidef := by
    rw [ginibreFlatEdgeKernel_sub_gap]
    exact (Matrix.posSemidef_conjTranspose_mul_self S).smul (by norm_num : 0≤(1/9:ℝ))
  have hΘ := (Matrix.posSemidef_conjTranspose_mul_self Θ).smul
    (div_nonneg hq (sub_nonneg.mpr h₁.le))
  unfold ginibreFlatEdgeSchur
  rw [add_sub_right_comm]
  exact h.add hΘ

theorem posDef_ginibreFlatEdgeSchur (n : ℕ) {q : ℝ} (hq : 0≤q) (h₁ : q<1) :
    (ginibreFlatEdgeSchur n q).PosDef := by
  have hI : ((2/9:ℝ) • (1:M n)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num : 0<(2/9:ℝ))
  have h := hI.add_posSemidef (posSemidef_ginibreFlatEdgeSchur_sub_gap n hq h₁)
  have he : (2/9:ℝ) • (1:M n)+(ginibreFlatEdgeSchur n q-(2/9:ℝ) • (1:M n)) =
      ginibreFlatEdgeSchur n q := by abel
  rwa [he] at h

end NHBandPoisson
