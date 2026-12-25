module

public import NHBandPoisson.CrossoverBulkPositiveTraceReadout
public import NHBandPoisson.CrossoverBulkPositiveBilinearLag

/-! The positive trace readouts on the Gaussian frame carry exactly
the inverse-width normalizations of the empirical bilinear lags. -/

@[expose] public noncomputable section

open Matrix
open scoped Fin.CommRing Fin.IntCast

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "I" => (F×F)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "D" => (Fin 3×I→ℝ)

def crossoverBulkPositiveGaussianReference (w : ℕ→ℝ) (W : ℝ) (z : J×I→ℝ) (i : J) : X :=
  crossoverBulkPositiveCoordinateLinear ((Real.sqrt W)⁻¹ •
    crossoverFilteredCoordinate (finRotate (l+1)).symm (Finset.range (l+1)) w z i)

private theorem crossoverBulkPositiveCoordinatePatch_smul (u : ℝ) (x : J→I→ℝ) (i : J) :
    crossoverBulkPositiveCoordinatePatch (fun j ↦ u • x j) i=
      u • crossoverBulkPositiveCoordinatePatch x i := rfl

private theorem bilinear_sqrtInv_smul_eq (B : D→ₗ[ℝ] D→ₗ[ℝ] ℂ) {W : ℝ} (hW : 0<W) (x y : D) :
    B ((Real.sqrt W)⁻¹ • x) ((Real.sqrt W)⁻¹ • y)=B x y/(W:ℂ) := by
  simp only [LinearMap.map_smul,LinearMap.smul_apply,smul_smul]
  rw [← pow_two,inv_pow,
    Real.sq_sqrt hW.le,Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

theorem crossoverBulkPositiveTraceSingleReadout_gaussianReference_eq (a : ℂ) (w : ℕ→ℝ) {W : ℝ} (hW : 0<W)
    (z : J×I→ℝ) (c : Fin 9) :
    crossoverBulkPositiveTraceSingleReadout a (crossoverBulkPositiveGaussianReference w W z) c =
      ((k:ℂ)+1)*crossoverBulkPositiveTraceWeight a c*
        crossoverBulkPositiveBilinearCoordinateLag (crossoverBulkPositiveQuadraticCoordinateReadout c) w W 0 z := by
  let Y := crossoverFilteredCoordinate (finRotate (l+1)).symm (Finset.range (l+1)) w z
  let X₀ := crossoverBulkPositiveGaussianReference w W z
  have h (i : J) :
      (crossoverBulkPhysicalPositiveQuadraticStencil c
        (crossoverBulkPositiveNeighborField X₀ i) (crossoverBulkPositiveNeighborField X₀ i)).trace=
      crossoverBulkPositiveQuadraticCoordinateReadout c
        (crossoverBulkPositiveCoordinatePatch Y i) (crossoverBulkPositiveCoordinatePatch Y i)/(W:ℂ) := by
    have h₁ := trace_crossoverBulkPhysicalTensorLeftQuadratic_eq_coordinateReadout
      (k:=k) (fun i ↦ (Real.sqrt W)⁻¹ • Y i) c i
    dsimp only at h₁
    rw [crossoverBulkPhysicalTensorLeftQuadratic_eq_positive_stencil,
      crossoverBulkPositiveCoordinatePatch_smul,bilinear_sqrtInv_smul_eq _ hW] at h₁
    exact h₁
  simp only [X₀,h,← Finset.sum_div,crossoverBulkPositiveBilinearCoordinateLag,add_zero,
    crossoverBulkPositiveTraceSingleReadout]
  rfl

theorem crossoverBulkPositiveTracePairReadout_gaussianReference_eq (a : ℂ) (w : ℕ→ℝ) {W : ℝ} (hW : 0<W)
    (z : J×I→ℝ) (c d : Fin 9) (j : J) :
    crossoverBulkPositiveTracePairReadout a (crossoverBulkPositiveGaussianReference w W z) c d j =
      ((k:ℂ)+1)*crossoverBulkPositiveTraceWeight a c*crossoverBulkPositiveTraceWeight a d*
        crossoverBulkPositiveBilinearCoordinateLag (crossoverBulkPositivePairCoordinateReadout c d) w W j z := by
  let Y := crossoverFilteredCoordinate (finRotate (l+1)).symm (Finset.range (l+1)) w z
  let X₀ := crossoverBulkPositiveGaussianReference w W z
  have h (i : J) :
      (crossoverBulkPhysicalPositiveLinearStencil c (crossoverBulkPositiveNeighborField X₀ i)*
        crossoverBulkPhysicalPositiveLinearStencil d (crossoverBulkPositiveNeighborField X₀ (i+j))).trace=
      crossoverBulkPositivePairCoordinateReadout c d
        (crossoverBulkPositiveCoordinatePatch Y i) (crossoverBulkPositiveCoordinatePatch Y (i+j))/(W:ℂ) := by
    change (crossoverBulkPhysicalPositiveLinearStencil c (crossoverBulkPositiveNeighborField
      (fun j ↦ crossoverBulkPositiveCoordinateLinear ((Real.sqrt W)⁻¹ • Y j)) i)*
      crossoverBulkPhysicalPositiveLinearStencil d (crossoverBulkPositiveNeighborField
        (fun j ↦ crossoverBulkPositiveCoordinateLinear ((Real.sqrt W)⁻¹ • Y j)) (i+j))).trace=_
    rw [crossoverBulkPositiveNeighborField_coord,crossoverBulkPositiveNeighborField_coord,
      crossoverBulkPositiveCoordinatePatch_smul,crossoverBulkPositiveCoordinatePatch_smul,
      ← bilinear_sqrtInv_smul_eq _ hW]
    rfl
  simp only [X₀,h,← Finset.sum_div,crossoverBulkPositiveBilinearCoordinateLag,crossoverBulkPositiveTracePairReadout]
  rfl

end NHBandPoisson
