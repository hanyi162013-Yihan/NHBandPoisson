module

public import NHBandPoisson.CrossoverCenterPhysicalDeterminantExpansion
public import NHBandPoisson.CrossoverCenterAngularWinding

/-! Closed positive increments remove the extensive spatial first
trace, while the compact first trace gives the exact winding sign. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "P[" k "]" => Matrix (F[k]×F[k]) (F[k]×F[k]) ℂ
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "V[" k "," l "]" => (J[l]×(F[k]×F[k])→ℝ)

def crossoverCenterPhysicalTraceLogQuadratic {k l : ℕ} (x : J[l]→X[k]) (Y : J[l]→M[k]) : ℂ :=
  let T := crossoverCenterPhysicalTensorTerms x Y
  let B := ∑ j, (T j).linear
  let Q := ∑ j, (T j).quadratic (crossoverCenterPhysicalTensorLeftQuadratic x j)
    (crossoverCenterPhysicalTensorRightQuadratic Y j)
  let A := ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P[k])
  crossoverEdgeTraceLogCoefficient A B Q

set_option maxHeartbeats 10500000 in
theorem exists_crossoverCenterPhysicalSignedDeterminant_quadratic_error (k : ℕ) :
    ∃ C ε : ℝ, 0≤C ∧ 0<ε ∧ ∀ (l : ℕ), 3≤l+1 →
      ∀ (x : J[l]→X[k]) (Z : V[k,l])
      (hZ : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements Z)=1),
      ginibreOrderedFinProduct (ginibreFrameTriangularUnit ∘ x)=1 →
      let Y := ginibreCyclicCoordinateMatrix Z
      ∀ (r : J[l]→ℝ) {ρ : ℝ}, 0≤ρ → ρ≤ε →
      (∀ i, 0≤r i ∧ r i≤ρ) → (∀ i, ‖Y i‖≤r i) →
      (∀ i, ginibreFrameCoordinateSize (x ((finRotate (l+1)).symm i))≤r i) →
      (∀ i, ginibreFrameCoordinateSize (x i)≤r i) →
      (∀ i, ginibreFrameCoordinateSize (x (finRotate (l+1) i))≤r i) →
      let A := ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P[k])
      let D := crossoverLocalGaugedAugmented (crossoverCenterPhysicalBackward x) (crossoverCenterPhysicalForward x)
        (fun _ ↦ 1) (crossoverCenterPhysicalAngular Y) 0
      let m := crossoverSourceCircleLoopWinding (crossoverSourceCompactDecodedTraceLoop Z hZ)
      ∃ z : ℂ, D.det=A.det*(-1:ℂ)^(((k+1:ℕ):ℤ)*m)*Complex.exp z ∧
        ‖z-crossoverCenterPhysicalTraceLogQuadratic x Y‖≤C*ρ*∑ i,(r i)^2 := by
  obtain ⟨C,ε,hC,hε,hDet⟩ := exists_crossoverCenterPhysicalDeterminant_quadratic_error k
  refine ⟨C,ε,hC,hε,?_⟩
  intro l hl x Z hZ hx Y r ρ hρ hε' hr hY hx₁ hx₂ hx₃ A D m
  obtain ⟨z,hNz,hE⟩ := hDet l hl x Y r hρ hε' hr hY hx₁ hx₂ hx₃
  let T := crossoverCenterPhysicalTensorTerms x Y
  let B := ∑ j, (T j).linear
  let p := (A⁻¹*B).trace
  change ‖z-(p+crossoverCenterPhysicalTraceLogQuadratic x Y)‖≤_ at hE
  have hP : p=(A⁻¹*crossoverCenterAngularEdgePerturbation (fun i ↦ (-Complex.I) • Y i)).trace := by
    unfold p B T
    rw [sum_linear_crossoverCenterPhysicalTensorTerms,Matrix.mul_add,Matrix.trace_add,
      trace_ginibreCenterInverse_mul_positiveMatrixLinear_of_closed_triangular x hx,zero_add]
  have hp : Complex.exp p=(-1:ℂ)^(((k+1:ℕ):ℤ)*m) := by
    rw [hP]
    exact exp_trace_ginibreCenterInverse_mul_angularLinear_eq_windingSign Z hZ
  refine ⟨z-p,?_,?_⟩
  · rw [← hp,mul_assoc,← Complex.exp_add,show p+(z-p)=z by abel]
    exact hNz
  · simpa only [sub_sub] using hE

end NHBandPoisson
