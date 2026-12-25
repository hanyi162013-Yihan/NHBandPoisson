module

public import NHBandPoisson.GinibreAngularBCHTrace
public import NHBandPoisson.GinibreComplexHermitianCoordinates
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! The derivative of the BCH commutator has zero trace in Hermitian coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "I" => F × F

theorem ginibreMatrixStdBasis_repr (A : M) (i j : F) :
    (Matrix.stdBasis ℂ F F).repr A (i,j) = A i j := by
  simp [Matrix.stdBasis]

def ginibreMatrixCommutatorLinear (X : M) : M →ₗ[ℂ] M :=
  LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X

theorem trace_ginibreMatrixCommutatorLinear_eq_zero (X : M) :
    LinearMap.trace ℂ M (ginibreMatrixCommutatorLinear X)=0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ F F)]
  change (∑ i : I, LinearMap.toMatrix (Matrix.stdBasis ℂ F F) (Matrix.stdBasis ℂ F F)
    (ginibreMatrixCommutatorLinear X) i i)=0
  simp only [LinearMap.toMatrix_apply]
  have hDiag (i j : F) :
      (Matrix.stdBasis ℂ F F).repr (ginibreMatrixCommutatorLinear X (Matrix.stdBasis ℂ F F (i,j))) (i,j) =
        X i i-X j j := by
    rw [ginibreMatrixStdBasis_repr,Matrix.stdBasis_eq_single]
    change (X*Matrix.single i j (1:ℂ)) i j-(Matrix.single i j (1:ℂ)*X) i j=_
    rw [Matrix.mul_single_apply_same,Matrix.single_mul_apply_same,mul_one,one_mul]
  have h :
      (∑ i : I, (Matrix.stdBasis ℂ F F).repr
        (ginibreMatrixCommutatorLinear X (Matrix.stdBasis ℂ F F i)) i) =
      (∑ i : I, (X i.1 i.1-X i.2 i.2)) :=
    Finset.sum_congr rfl (fun i _ ↦ hDiag i.1 i.2)
  rw [h,Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  exact (Equiv.prodComm F F).sum_comp (fun i : I ↦ X i.1 i.1) |>.symm

def ginibreComplexHermitianCoordinateEquiv (k₀ : ℕ) :
    (Fin k₀ × Fin k₀ → ℂ) ≃ₗ[ℂ] Matrix (Fin k₀) (Fin k₀) ℂ :=
  LinearEquiv.ofBijective (ginibreComplexHermitianMatrixLinear k₀)
    ⟨Function.LeftInverse.injective ginibreComplexHermitianReadout_matrix,
      Function.RightInverse.surjective ginibreComplexHermitianMatrix_readout⟩

theorem ginibreComplexHermitianCoordinateEquiv_symm_apply (X : M) :
    (ginibreComplexHermitianCoordinateEquiv k).symm X = ginibreComplexHermitianReadout X := by
  apply (ginibreComplexHermitianCoordinateEquiv k).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (ginibreComplexHermitianMatrix_readout X).symm

/-- The real coordinate matrix of the commutator contribution in a derivative block. -/
def ginibreAngularCommutatorCoordinateMatrix (X : M) : Matrix I I ℝ :=
  Matrix.of fun i j ↦
    (ginibreComplexHermitianReadout
      (ginibreAngularBCHCommutator X (ginibreHermitianRealCoordinates (Pi.single j 1))) i).re

theorem trace_ginibreAngularCommutatorCoordinateMatrix_eq_zero (X : M) :
    (ginibreAngularCommutatorCoordinateMatrix X).trace=0 := by
  let A : M →ₗ[ℂ] M := (Complex.I/2) • ginibreMatrixCommutatorLinear X
  have hA : LinearMap.trace ℂ M A=0 := by
    simp [A,trace_ginibreMatrixCommutatorLinear_eq_zero]
  let B := (Pi.basisFun ℂ I).map (ginibreComplexHermitianCoordinateEquiv k)
  rw [LinearMap.trace_eq_matrix_trace ℂ B] at hA
  have hBasis (i : I) : B i = ginibreHermitianRealCoordinates (Pi.single i 1) := by
    change ginibreComplexHermitianMatrix ((Pi.basisFun ℂ I) i) = _
    rw [Pi.basisFun_apply]
    have h : (Pi.single i (1:ℂ)) = fun j : I ↦ (((Pi.single i (1:ℝ) : I → ℝ) j : ℝ):ℂ) := by
      funext j
      by_cases h : j=i <;> simp [h]
    rw [h,ginibreComplexHermitianMatrix_real]
  have hRepr (Y : M) (i : I) : B.repr Y i = ginibreComplexHermitianReadout Y i := by
    dsimp only [B]
    rw [Module.Basis.map_repr,LinearEquiv.trans_apply,Pi.basisFun_repr,
      ginibreComplexHermitianCoordinateEquiv_symm_apply]
  have hTrace : (ginibreAngularCommutatorCoordinateMatrix X).trace =
      (LinearMap.toMatrix B B A).trace.re := by
    rw [Matrix.trace,Matrix.trace,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ginibreAngularCommutatorCoordinateMatrix X i i = (LinearMap.toMatrix B B A i i).re
    rw [LinearMap.toMatrix_apply,hRepr,hBasis]
    rfl
  rw [hTrace,hA,Complex.zero_re]

end NHBandPoisson
