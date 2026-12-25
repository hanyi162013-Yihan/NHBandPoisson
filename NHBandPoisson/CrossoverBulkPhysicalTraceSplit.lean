module

public import NHBandPoisson.CrossoverBulkSignedScalarDeterminant
public import NHBandPoisson.CrossoverBulkRadialTraceSplit
public import NHBandPoisson.CrossoverBulkPhysicalMixedLimit
public import NHBandPoisson.CrossoverBulkCompactTraceKernel
public import NHBandPoisson.CrossoverBulkPositiveTraceReadout

/-! The quadratic coefficient of the physical determinant splits
into three pure contributions and two mixed trace expressions. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker Fin.CommRing

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "U" => ComplexUnitary F
local notation "Block" => GinibreSpecialLinearBlocks M

private theorem crossoverBulkPhysicalTensorRightQuadratic_eq_compactStencil
    (q : ℝ) (Y : J→M) (c : Fin 9) :
    crossoverBulkPhysicalTensorRightQuadratic Y (crossoverBulkScalarRadialQuadratic q Y) c=
      crossoverBulkCompactQuadraticStencil q Y c := by
  funext i
  fin_cases c <;>
    simp [crossoverBulkPhysicalTensorRightQuadratic,crossoverBulkCompactQuadraticStencil,smul_pow,
      Complex.I_sq]

set_option maxHeartbeats 7000000 in
theorem crossoverBulkShiftedScalarQuadratic_eq_physicalTraceSplit (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (x : J→X) (S Y : J→M) (u : J→U) :
    let R (i : J) := S i-ginibreRingRadialShift (fun _ ↦ a) u i
    let R₁ (i : J) := ((‖a‖^2:ℝ):ℂ) • crossoverBulkScalarAngularLinear Y i
    let V := crossoverCenterPhysicalAngular Y
    let V₁ (i : J) := (-Complex.I) • Y i
    let A (i : J) := ginibreSpecialActualBlocks (crossoverCenterPhysicalBackward x i) (crossoverCenterPhysicalForward x i)
    let B (i : J) := crossoverBulkPhysicalSpecialLinear (x ((finRotate (l+1)).symm i)) (x i)
    let T := ginibreRingScalarDeterminantTerms a R R₁ V V₁ A B
    let G := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:P)
    let Z := crossoverBulkRadialLinearPatch (fun i ↦ S i-1)
    crossoverBulkShiftedScalarQuadratic a x S Y u=
      crossoverBulkPhysicalPositiveTrace a x+crossoverBulkPhysicalCompactTrace a R V Y A B+
        crossoverBulkPhysicalMixedTrace a R V Y A x-
        ((G⁻¹*Z)^2).trace/2-((G⁻¹*Z)*(G⁻¹*(∑ c,(T c).linear))).trace := by
  intro R R₁ V V₁ A B T G Z
  let Q := crossoverBulkPhysicalTensorLeftQuadratic x
  let D := crossoverBulkCompactQuadraticStencil (‖a‖^2) Y
  let E (i : J) := S i-1
  let T' := ginibreRingScalarDeterminantTerms a R (fun i ↦ R₁ i+E i) V V₁ A B
  have hR : crossoverBulkScalarRadialLinear (‖a‖^2) S Y=fun i ↦ R₁ i+E i := by
    funext i
    exact add_comm _ _
  unfold crossoverBulkShiftedScalarQuadratic
  simp only [hR,crossoverBulkPhysicalTensorRightQuadratic_eq_compactStencil]
  change crossoverEdgeTraceLogCoefficient G (∑ c,(T' c).linear) (∑ c,(T' c).quadratic (Q c) (D c))=_
  rw [crossoverEdgeTraceLogCoefficient_ginibreRingScalarDeterminantTerms_add_radial a R R₁ E V V₁ A B Q D,
    crossoverEdgeTraceLogCoefficient_shiftedTensorTerms_flavor_split]
  let positive := crossoverEdgeTraceLogCoefficient G (∑ c,(T c).embed (T c).leftLinearTensor)
    (∑ c,(T c).embed ((T c).leftQuadraticTensor (Q c)))
  let compact := crossoverBulkPhysicalCompactTrace a R V Y A B
  let mixed := crossoverBulkPhysicalMixedTrace a R V Y A x
  let radial := ((G⁻¹*Z)^2).trace/2
  let cross := ((G⁻¹*Z)*(G⁻¹*(∑ c,(T c).linear))).trace
  change positive+compact+mixed-radial-cross=crossoverBulkPhysicalPositiveTrace a x+compact+mixed-radial-cross
  have hPositive : positive=crossoverBulkPhysicalPositiveTrace a x :=
    (crossoverBulkPhysicalPositiveTensorTrace_eq_traceLag a hA R R₁ V V₁ A x).trans
      (crossoverBulkPhysicalPositiveTrace_eq_traceLag a hA x).symm
  exact congrArg (fun t : ℂ ↦ t+compact+mixed-radial-cross) hPositive

end NHBandPoisson
