module

public import NHBandPoisson.GinibreAngularQuadratic
public import NHBandPoisson.GinibreAngularFilterOperator
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-! The cyclic angular Hessian is the Gram matrix of the filtered difference operator. -/

@[expose] public noncomputable section

open Matrix Equiv

namespace NHBandPoisson

local notation "M" n => Matrix (Fin n) (Fin n) ℝ

def ginibreCyclicShiftMatrix (n : ℕ) : M n :=
  Equiv.Perm.permMatrix ℝ (finRotate n).symm

def ginibreCycleAveragingMatrix (n : ℕ) : M n :=
  (1/3:ℝ) • (1+ginibreCyclicShiftMatrix n+(ginibreCyclicShiftMatrix n).transpose)

def ginibreAngularHessianMatrix (n : ℕ) (q : ℝ) : M n :=
  (1-ginibreCycleAveragingMatrix n)*(1+(1-2*q) • ginibreCycleAveragingMatrix n)

theorem ginibreCyclicShiftMatrix_transpose_mul (n : ℕ) :
    (ginibreCyclicShiftMatrix n).transpose*ginibreCyclicShiftMatrix n=1 := by
  unfold ginibreCyclicShiftMatrix
  rw [Matrix.transpose_permMatrix,← Matrix.permMatrix_mul,mul_inv_cancel,Matrix.permMatrix_one]

theorem ginibreCyclicShiftMatrix_mul_transpose (n : ℕ) :
    ginibreCyclicShiftMatrix n*(ginibreCyclicShiftMatrix n).transpose=1 := by
  unfold ginibreCyclicShiftMatrix
  rw [Matrix.transpose_permMatrix,← Matrix.permMatrix_mul,inv_mul_cancel,Matrix.permMatrix_one]

theorem ginibreCyclicFilterMatrix_eq_shift (n : ℕ) (β₀ β₁ : ℝ) :
    ginibreCyclicFilterMatrix n β₀ β₁=β₁ • (1:M n)+β₀ • ginibreCyclicShiftMatrix n :=
  ginibreCyclicFilterMatrix_eq_permMatrix n β₀ β₁

theorem ginibreAngularHessianMatrix_eq_gram (n : ℕ) (q : ℝ) (hq : 0≤q) (hq' : q<1) :
    let S := ginibreCyclicShiftMatrix n
    let A := (1:M n)-S
    let β₀ := ginibreAngularIncrementWeight q
    let β₁ := 1-β₀
    let Φ := ginibreCyclicFilterMatrix n β₀ β₁
    ginibreAngularHessianMatrix n q =
      (2*(1-q)/3) • (A.transpose*Φ.transpose*Φ*A) := by
  let S := ginibreCyclicShiftMatrix n
  let A := (1:M n)-S
  let T := S+S.transpose
  let β₀ := ginibreAngularIncrementWeight q
  let β₁ := 1-β₀
  let Φ := ginibreCyclicFilterMatrix n β₀ β₁
  let P := ginibreCycleAveragingMatrix n
  let Γ := Φ.transpose*Φ
  let c := 2*(1-q)/3
  have hSL : S.transpose*S=1 := ginibreCyclicShiftMatrix_transpose_mul n
  have hSR : S*S.transpose=1 := ginibreCyclicShiftMatrix_mul_transpose n
  have hΦ : Φ=β₁ • (1:M n)+β₀ • S := ginibreCyclicFilterMatrix_eq_shift n β₀ β₁
  have hΓ : Γ=(β₀^2+β₁^2) • (1:M n)+(β₀*β₁) • T := by
    unfold Γ
    rw [hΦ]
    simp only [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_one,Matrix.mul_add,
      Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.one_mul,Matrix.mul_one,
      hSL,pow_two,add_smul,smul_add,T,mul_comm β₁ β₀]
    abel
  have hLap : A.transpose*A=(2:ℝ) • (1:M n)-T := by
    simp only [A,Matrix.transpose_sub,Matrix.transpose_one,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.one_mul,Matrix.mul_one,hSL,T,two_smul]
    abel
  have hComm : Commute Γ A := by
    change Γ*A=A*Γ
    rw [hΓ]
    simp only [A,T,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,hSL,hSR]
    module
  obtain ⟨hSq,hCross⟩ := ginibreAngularIncrementWeight_coefficients q hq hq'
  change ((1-q)/3)*(β₀^2+β₁^2)=(2-q)/9 at hSq
  change ((1-q)/3)*(2*β₀*β₁)=(1-2*q)/9 at hCross
  have h1 : c*(β₀^2+β₁^2)=(4-2*q)/9 := by dsimp only [c]; nlinarith only [hSq]
  have h2 : c*(β₀*β₁)=(1-2*q)/9 := by dsimp only [c]; nlinarith only [hCross]
  have hCG : c • Γ = ((4-2*q)/9) • (1:M n)+((1-2*q)/9) • T := by
    rw [hΓ,smul_add,smul_smul,smul_smul,h1,h2]
  have hP : P=(1/3:ℝ) • ((1:M n)+T) := by
    unfold P ginibreCycleAveragingMatrix T S
    rw [add_assoc]
  have hLeft : 1-P=(1/3:ℝ) • ((2:ℝ) • (1:M n)-T) := by rw [hP]; module
  have hRight : 1+(1-2*q) • P =
      ((4-2*q)/3) • (1:M n)+((1-2*q)/3) • T := by rw [hP]; module
  change (1-P)*(1+(1-2*q) • P)=c • (A.transpose*Φ.transpose*Φ*A)
  rw [hLeft,hRight,Matrix.smul_mul,← Matrix.mul_smul,smul_add,smul_smul,smul_smul]
  have hCoeff1 : (1/3:ℝ)*((4-2*q)/3)=(4-2*q)/9 := by ring
  have hCoeff2 : (1/3:ℝ)*((1-2*q)/3)=(1-2*q)/9 := by ring
  rw [hCoeff1,hCoeff2,← hCG,Matrix.mul_smul,← hLap]
  congr 1
  calc
    _ = A.transpose*(A*Γ) := Matrix.mul_assoc _ _ _
    _ = A.transpose*(Γ*A) := congrArg (fun X : M n ↦ A.transpose*X) hComm.eq.symm
    _ = (A.transpose*Γ)*A := (Matrix.mul_assoc _ _ _).symm
    _ = _ := by unfold Γ; rw [← Matrix.mul_assoc A.transpose Φ.transpose Φ]

end NHBandPoisson
