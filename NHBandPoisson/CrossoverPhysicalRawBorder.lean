module

public import NHBandPoisson.GinibreRingFrameModeReadout
public import NHBandPoisson.GinibreFrameTensorNormalization

/-! The actual special determinant is the ambient physical residual
with the raw site and edge normals, with exact Fourier calibration. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "A" => (P×Fin l)⊕P
local notation "I" => J×P
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))

def crossoverPhysicalRawNormals (x : X) : Matrix (I⊕I) (P⊕P) ℂ :=
  let H := ginibreFrameTensorPhysicalPrefix x
  let S := ginibreCycleFrameAdjoint l H
  let v : Matrix A P ℂ := ginibreCycleNormalColumns l
  let e := ginibreCycleModeToRingIndex l P
  (Matrix.fromBlocks (S*v) 0 0 (S⁻¹ᴴ*v)).submatrix (Equiv.sumCongr e e).symm id

def crossoverPhysicalRawBorder (x : X) (A₀ : Matrix (I⊕I) (I⊕I) ℂ) :
    Matrix ((P⊕P)⊕(I⊕I)) ((P⊕P)⊕(I⊕I)) ℂ :=
  let C := crossoverPhysicalRawNormals x
  Matrix.fromBlocks 0 Cᴴ C A₀

end NHBandPoisson
