module

public import NHBandPoisson.CrossoverBulkPositivePolarization
public import NHBandPoisson.CrossoverBulkPositiveCoordinates

/-! Coordinate readouts for the pure quadratic positive-frame traces
of the physical scalar determinant. -/

@[expose] public noncomputable section

open Matrix
open scoped Fin.CommRing Fin.IntCast

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "M" => Matrix F F ℂ
local notation "I" => (F×F)
local notation "D" => (Fin 3×I→ℝ)
local notation "Block" => GinibreSpecialLinearBlocks M

def crossoverBulkPositiveQuadraticCoordinateReadout (c : Fin 9) : D→ₗ[ℝ] D→ₗ[ℝ] ℂ :=
  ((crossoverBulkPhysicalPositiveQuadraticStencil c).compl₁₂
    (crossoverBulkPositiveNeighborLinear (k:=k)) (crossoverBulkPositiveNeighborLinear (k:=k))).compr₂ₛₗ
      (Matrix.traceLinearMap F ℝ ℂ)

def crossoverBulkPositivePairCoordinateReadout (c d : Fin 9) : D→ₗ[ℝ] D→ₗ[ℝ] ℂ :=
  ((LinearMap.mul ℝ M).compl₁₂
    ((crossoverBulkPhysicalPositiveLinearStencil c).comp (crossoverBulkPositiveNeighborLinear (k:=k)))
    ((crossoverBulkPhysicalPositiveLinearStencil d).comp (crossoverBulkPositiveNeighborLinear (k:=k)))).compr₂ₛₗ
      (Matrix.traceLinearMap F ℝ ℂ)

def crossoverBulkPositiveCoordinatePatch (x : J→I→ℝ) (i : J) : D :=
  fun p ↦ x (i+Int.cast (crossoverBulkTraceStencilOffset p.1)) p.2

theorem crossoverBulkPositiveNeighborField_coord (x : J→I→ℝ) (i : J) :
    crossoverBulkPositiveNeighborField (fun j ↦ crossoverBulkPositiveCoordinateLinear (x j)) i =
      crossoverBulkPositiveNeighborLinear (crossoverBulkPositiveCoordinatePatch x i) := by
  funext s
  simp only [crossoverBulkPositiveNeighborField,crossoverBulkPositiveCoordinateLinear_apply,
    crossoverBulkPositiveNeighborLinear_apply,crossoverBulkPositiveCoordinatePatch]

theorem trace_crossoverBulkPhysicalTensorLeftQuadratic_eq_coordinateReadout
    (x : J→I→ℝ) (c : Fin 9) (i : J) :
    let X₀ (j : J) := crossoverBulkPositiveCoordinateLinear (x j)
    let p := crossoverBulkPositiveCoordinatePatch x i
    (crossoverBulkPhysicalTensorLeftQuadratic X₀ c i).trace =
      crossoverBulkPositiveQuadraticCoordinateReadout c p p := by
  intro X₀ p
  rw [crossoverBulkPhysicalTensorLeftQuadratic_eq_positive_stencil]
  simp only [X₀,crossoverBulkPositiveNeighborField_coord,p]
  rfl

theorem trace_ginibreRingScalarDeterminantTerms_linearLeft_pair_eq_coordinateReadout
    (a : ℂ) (R R₁ V V₁ : J→M) (A : J→Block) (x : J→I→ℝ) (c d : Fin 9) (i j : J) :
    let X₀ (j : J) := crossoverBulkPositiveCoordinateLinear (x j)
    let B (j : J) := crossoverBulkPhysicalSpecialLinear (X₀ ((finRotate (l+1)).symm j)) (X₀ j)
    let T := ginibreRingScalarDeterminantTerms a R R₁ V V₁ A B
    ((T c).linearLeft i*(T d).linearLeft j).trace=
      crossoverBulkPositivePairCoordinateReadout c d (crossoverBulkPositiveCoordinatePatch x i)
        (crossoverBulkPositiveCoordinatePatch x j) := by
  intro X₀ B T
  rw [show (T c).linearLeft i=_ from
    ginibreRingScalarDeterminantTerms_linearLeft_positive_stencil a R R₁ V V₁ A X₀ c i,
    show (T d).linearLeft j=_ from
      ginibreRingScalarDeterminantTerms_linearLeft_positive_stencil a R R₁ V V₁ A X₀ d j]
  simp only [X₀,crossoverBulkPositiveNeighborField_coord]
  rfl

end NHBandPoisson
