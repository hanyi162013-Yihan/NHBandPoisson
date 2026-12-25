module

public import NHBandPoisson.CrossoverPhysicalTensorPaths
public import NHBandPoisson.CrossoverBlockEulerResponseGrowth

/-! The evolution field is real-linear in the complex tensor source.
The readout field depends only on the positive and angular paths. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => F×F
local notation "N" => P⊕P
local notation "H" => Matrix P P ℂ
local notation "d" => Fintype.card N
local notation "T" => Matrix (Fin d) (Fin d) ℂ
local notation "CT" => C(unitInterval,T)
local notation "Path" => C(unitInterval,EuclideanSpace ℂ P)
local notation "G" => ComplexUnitary F
local notation "PP" => CrossoverPositiveGramPath k

def crossoverPhysicalTensorEvolution (a : G) (c : ℂ) (p : PP) (u : Path) : H →ₗ[ℝ] CT where
  toFun Z := (crossoverPhysicalTensorPaths a Z c p u).1
  map_add' X Y := by
    apply ContinuousMap.ext
    intro t
    let w := crossoverPhysicalTensorWeights a p.val u t
    let e := (Fintype.equivFin N).symm
    change (Matrix.fromBlocks (0:H) (-(c • ((X+Y)*w.2))) (-(c • ((X+Y)ᴴ*w.1))) 0).submatrix e e=
      (Matrix.fromBlocks (0:H) (-(c • (X*w.2))) (-(c • (Xᴴ*w.1))) (0:H)).submatrix e e+
      (Matrix.fromBlocks (0:H) (-(c • (Y*w.2))) (-(c • (Yᴴ*w.1))) (0:H)).submatrix e e
    let B (Z : H) : Matrix N N ℂ :=
      Matrix.fromBlocks 0 (-(c • (Z*w.2))) (-(c • (Zᴴ*w.1))) 0
    change (B (X+Y)).submatrix e e=(B X+B Y).submatrix e e
    apply congrArg (fun m : Matrix N N ℂ ↦ m.submatrix e e)
    simp only [B,Matrix.conjTranspose_add,Matrix.add_mul,smul_add,neg_add,
      Matrix.fromBlocks_add,add_zero]
  map_smul' r Z := by
    apply ContinuousMap.ext
    intro t
    let w := crossoverPhysicalTensorWeights a p.val u t
    let e := (Fintype.equivFin N).symm
    change (Matrix.fromBlocks (0:H) (-(c • ((r • Z)*w.2))) (-(c • ((r • Z)ᴴ*w.1))) 0).submatrix e e=
      r • (Matrix.fromBlocks (0:H) (-(c • (Z*w.2))) (-(c • (Zᴴ*w.1))) (0:H)).submatrix e e
    let B (X : H) : Matrix N N ℂ :=
      Matrix.fromBlocks 0 (-(c • (X*w.2))) (-(c • (Xᴴ*w.1))) 0
    change (B (r • Z)).submatrix e e=(r • B Z).submatrix e e
    apply congrArg (fun m : Matrix N N ℂ ↦ m.submatrix e e)
    simp only [B,Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,
      Matrix.fromBlocks_smul,smul_zero,smul_comm c r,smul_neg]

theorem crossoverPhysicalTensorReadout_source_eq (a : G) (c : ℂ) (p : PP) (u : Path) (Z Z' : H) :
    (crossoverPhysicalTensorPaths a Z c p u).2=(crossoverPhysicalTensorPaths a Z' c p u).2 := rfl

local notation "Aug" => Matrix (Fin d⊕Fin d) (Fin d⊕Fin d) ℂ

def crossoverBlockEulerAugmentedEvolution : CT →ₗ[ℝ] C(unitInterval,Aug) where
  toFun C := crossoverBlockEulerAugmentedPath C 0
  map_add' C D := by
    apply ContinuousMap.ext
    intro t
    change Matrix.fromBlocks (C t+D t) (0:T) 0 0=
      Matrix.fromBlocks (C t) (0:T) 0 0+Matrix.fromBlocks (D t) (0:T) 0 0
    rw [Matrix.fromBlocks_add,add_zero]
  map_smul' r C := by
    apply ContinuousMap.ext
    intro t
    change Matrix.fromBlocks (r • C t) (0:T) 0 0=r • Matrix.fromBlocks (C t) (0:T) 0 (0:T)
    simp only [Matrix.fromBlocks_smul,smul_zero]

theorem crossoverBlockEulerAugmentedPath_eq_evolution_add (C E : CT) :
    crossoverBlockEulerAugmentedPath C E=
      crossoverBlockEulerAugmentedEvolution C+crossoverBlockEulerAugmentedPath 0 E := by
  apply ContinuousMap.ext
  intro t
  change Matrix.fromBlocks (C t) (0:T) (E t) 0=
    Matrix.fromBlocks (C t) (0:T) 0 0+Matrix.fromBlocks (0:T) (0:T) (E t) 0
  simp only [Matrix.fromBlocks_add,add_zero,zero_add]

end NHBandPoisson
