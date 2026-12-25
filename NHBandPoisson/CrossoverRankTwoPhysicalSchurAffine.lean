module

public import NHBandPoisson.CrossoverPhysicalTensorSourceLinearity

/-! The rank-two physical tensor source is affine over the reals
in the planar Schur coordinate. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator NNReal

namespace NHBandPoisson

local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "P" => F×F
local notation "N" => P⊕P
local notation "H" => Matrix P P ℂ
local notation "G" => ComplexUnitary F
local notation "State" => (C(unitInterval, F → ℝ) × C(unitInterval, F → F → ℂ))
local notation "Path" => C(unitInterval,EuclideanSpace ℂ P)

def crossoverRankTwoPhysicalSchurDeterminant (a : G) (c : ℂ) (x : State) (y : Path)
    (z w u : ℂ) : ℂ :=
  let Z := crossoverTensorSource !![z,0;0,w] !![z,u;0,w]
  let E := crossoverPhysicalTensorPaths a Z c (crossoverPhysicalLimitGram x) y
  crossoverBlockEulerResponseDeterminant E.1 E.2

theorem crossoverRankTwoTensorSource_affine (z w u : ℂ) :
    let Z₀ := crossoverTensorSource !![z,0;0,w] !![z,0;0,w]
    let Z₁ := -((!![0,1;0,0] : M) ⊗ₖ (1:M))
    crossoverTensorSource !![z,0;0,w] !![z,u;0,w]=
      Z₀+u.re • Z₁+u.im • (Complex.I • Z₁) := by
  intro Z₀ Z₁
  have hT : (!![z,u;0,w]:M)=!![z,0;0,w]+u • (!![0,1;0,0]:M) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply,smul_eq_mul]
  have hZ : crossoverTensorSource !![z,0;0,w] !![z,u;0,w]=Z₀+u • Z₁ := by
    unfold Z₀ Z₁ crossoverTensorSource
    rw [hT,Matrix.add_kronecker,Matrix.smul_kronecker,smul_neg,sub_add_eq_sub_sub,sub_eq_add_neg]
  rw [hZ]
  have h : u • Z₁=u.re • Z₁+u.im • (Complex.I • Z₁) := by
    ext i j
    simp only [Matrix.smul_apply,Matrix.add_apply,Complex.real_smul,smul_eq_mul]
    calc
      _ = ((u.re:ℂ)+(u.im:ℂ)*Complex.I)*Z₁ i j :=
        congrArg (fun v : ℂ ↦ v*Z₁ i j) (Complex.re_add_im u).symm
      _ = _ := by ring
  rw [h,add_assoc]

end NHBandPoisson
