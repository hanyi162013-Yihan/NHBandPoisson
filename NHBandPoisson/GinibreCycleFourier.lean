module

public import NHBandPoisson.GinibreAngularHessianFactor
public import NHBandPoisson.GinibreCycleNormalizingFactors
public import Mathlib.LinearAlgebra.Vandermonde

/-! The Fourier basis diagonalizes both shifts and their cyclic average. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

local notation "M" n => Matrix (Fin n) (Fin n) ℂ

def ginibreCycleFourierMatrix (n : ℕ) (ζ : ℂ) : M n :=
  Matrix.vandermonde (fun i : Fin n ↦ ζ^(i:ℕ))

def ginibreForwardShiftComplex (n : ℕ) : M n :=
  Equiv.Perm.permMatrix ℂ (finRotate n)

def ginibreCycleAveragingComplex (n : ℕ) : M n :=
  (1/3:ℂ) • (1+ginibreForwardShiftComplex n+(ginibreForwardShiftComplex n).transpose)

theorem isUnit_det_ginibreCycleFourierMatrix {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    IsUnit (ginibreCycleFourierMatrix n ζ).det := by
  apply isUnit_iff_ne_zero.mpr
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j h
  exact Fin.ext (hζ.pow_inj i.isLt j.isLt h)

theorem ginibreCycleFourierMatrix_rotate {l : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (l+1))
    (i j : Fin (l+1)) :
    ginibreCycleFourierMatrix (l+1) ζ (finRotate (l+1) i) j =
      ginibreCycleFourierMatrix (l+1) ζ i j*ζ^(j:ℕ) := by
  simp only [ginibreCycleFourierMatrix,Matrix.vandermonde_apply,← pow_mul]
  induction i using Fin.lastCases with
  | last =>
    rw [finRotate_last]
    change ζ^(0*(j:ℕ))=ζ^(l*(j:ℕ))*ζ^(j:ℕ)
    rw [zero_mul,pow_zero,← pow_add,← Nat.succ_mul,pow_mul,hζ.pow_eq_one,one_pow]
  | cast i =>
    rw [finRotate_of_lt (show (i.castSucc:ℕ)<l from i.isLt)]
    change ζ^(((i:ℕ)+1)*(j:ℕ))=ζ^((i:ℕ)*(j:ℕ))*ζ^(j:ℕ)
    rw [Nat.add_mul,one_mul,pow_add]

theorem ginibreForwardShiftComplex_fourier {l : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (l+1)) :
    ginibreForwardShiftComplex (l+1)*ginibreCycleFourierMatrix (l+1) ζ =
      ginibreCycleFourierMatrix (l+1) ζ*Matrix.diagonal (fun j : Fin (l+1) ↦ ζ^(j:ℕ)) := by
  ext i j
  rw [Matrix.mul_diagonal]
  change (ginibreForwardShiftComplex (l+1) *ᵥ (fun a ↦ ginibreCycleFourierMatrix (l+1) ζ a j)) i = _
  rw [ginibreForwardShiftComplex,Matrix.permMatrix_mulVec,Function.comp_apply]
  exact ginibreCycleFourierMatrix_rotate hζ i j

theorem ginibreForwardShiftComplex_transpose_fourier {l : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (l+1)) :
    (ginibreForwardShiftComplex (l+1)).transpose*ginibreCycleFourierMatrix (l+1) ζ =
      ginibreCycleFourierMatrix (l+1) ζ*Matrix.diagonal (fun j : Fin (l+1) ↦ (ζ^(j:ℕ))⁻¹) := by
  let P := ginibreForwardShiftComplex (l+1)
  let F := ginibreCycleFourierMatrix (l+1) ζ
  let d (j : Fin (l+1)) := ζ^(j:ℕ)
  have hζ₀ : ζ≠0 := (hζ.isUnit (Nat.succ_ne_zero _)).ne_zero
  have hDP : (Matrix.diagonal d)*Matrix.diagonal (fun j ↦ (d j)⁻¹)=1 := by
    rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext j
    exact mul_inv_cancel₀ (pow_ne_zero _ hζ₀)
  have hP : P.transpose*P=1 := by
    unfold P ginibreForwardShiftComplex
    rw [Matrix.transpose_permMatrix,← Matrix.permMatrix_mul,mul_inv_cancel,Matrix.permMatrix_one]
  have h := ginibreForwardShiftComplex_fourier hζ
  change P.transpose*F=F*Matrix.diagonal (fun j ↦ (d j)⁻¹)
  calc
    _ = P.transpose*(F*((Matrix.diagonal d)*Matrix.diagonal (fun j ↦ (d j)⁻¹))) := by
      rw [hDP,Matrix.mul_one]
    _ = P.transpose*((P*F)*Matrix.diagonal (fun j ↦ (d j)⁻¹)) := by
      rw [← Matrix.mul_assoc F,← h]
    _ = _ := by rw [← Matrix.mul_assoc P.transpose,← Matrix.mul_assoc P.transpose,hP,Matrix.one_mul]

theorem ginibreCycleAveragingComplex_fourier {l : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (l+1)) :
    ginibreCycleAveragingComplex (l+1)*ginibreCycleFourierMatrix (l+1) ζ =
      ginibreCycleFourierMatrix (l+1) ζ*
        Matrix.diagonal (fun j : Fin (l+1) ↦ (1+ζ^(j:ℕ)+(ζ^(j:ℕ))⁻¹)/3) := by
  rw [ginibreCycleAveragingComplex,Matrix.smul_mul,Matrix.add_mul,Matrix.add_mul,Matrix.one_mul,
    ginibreForwardShiftComplex_fourier hζ,ginibreForwardShiftComplex_transpose_fourier hζ]
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.mul_diagonal,smul_eq_mul]
  ring

end NHBandPoisson
