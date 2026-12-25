module

public import NHBandPoisson.GinibreAngularJacobianCommutator

/-! Continuous linear maps for the real coordinates of the Hermitian angular chart. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

def ginibreOfRealCoordinatesLinear (k : ℕ) :
    (Fin k × Fin k → ℝ) →ₗ[ℝ] (Fin k × Fin k → ℂ) where
  toFun x i := (x i:ℂ)
  map_add' x y := by funext i; exact Complex.ofReal_add _ _
  map_smul' r x := by
    funext i
    change ((r*x i:ℝ):ℂ) = r • (x i:ℂ)
    rw [Complex.real_smul,Complex.ofReal_mul]

def ginibreReCoordinatesLinear (k : ℕ) :
    (Fin k × Fin k → ℂ) →ₗ[ℝ] (Fin k × Fin k → ℝ) where
  toFun x i := (x i).re
  map_add' x y := by funext i; exact Complex.add_re _ _
  map_smul' r x := by funext i; exact Complex.smul_re r (x i)

def ginibreHermitianCoordinateMap (k : ℕ) :
    (Fin k × Fin k → ℝ) →L[ℝ] Matrix (Fin k) (Fin k) ℂ :=
  (((ginibreComplexHermitianMatrixLinear k).restrictScalars ℝ).comp
    (ginibreOfRealCoordinatesLinear k)).toContinuousLinearMap

def ginibreHermitianCoordinateReadout (k : ℕ) :
    Matrix (Fin k) (Fin k) ℂ →L[ℝ] (Fin k × Fin k → ℝ) :=
  ((ginibreReCoordinatesLinear k).comp
    ((ginibreComplexHermitianCoordinateEquiv k).symm.toLinearMap.restrictScalars ℝ)).toContinuousLinearMap

theorem ginibreHermitianCoordinateMap_apply {k : ℕ} (x : Fin k × Fin k → ℝ) :
    ginibreHermitianCoordinateMap k x = ginibreHermitianRealCoordinates x :=
  ginibreComplexHermitianMatrix_real x

theorem ginibreHermitianCoordinateReadout_apply {k : ℕ} (X : Matrix (Fin k) (Fin k) ℂ) (i : Fin k × Fin k) :
    ginibreHermitianCoordinateReadout k X i = (ginibreComplexHermitianReadout X i).re := by
  change (((ginibreComplexHermitianCoordinateEquiv k).symm X) i).re = _
  rw [ginibreComplexHermitianCoordinateEquiv_symm_apply]

theorem ginibreHermitianCoordinateReadout_leftInverse (k : ℕ) :
    Function.LeftInverse (ginibreHermitianCoordinateReadout k) (ginibreHermitianCoordinateMap k) := by
  intro x
  funext i
  rw [ginibreHermitianCoordinateReadout_apply,ginibreHermitianCoordinateMap_apply,
    ← ginibreComplexHermitianMatrix_real,ginibreComplexHermitianReadout_matrix,Complex.ofReal_re]

theorem ginibreAngularCommutatorCoordinateMatrix_apply {k : ℕ}
    (X : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k × Fin k) :
    ginibreAngularCommutatorCoordinateMatrix X i j =
      ginibreHermitianCoordinateReadout k
        (ginibreAngularBCHCommutator X (ginibreHermitianCoordinateMap k (Pi.single j 1))) i := by
  rw [ginibreHermitianCoordinateMap_apply,ginibreHermitianCoordinateReadout_apply]
  rfl

end NHBandPoisson
