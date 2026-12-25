module

public import NHBandPoisson.CrossoverBulkSignedScalarDeterminant

/-! Removing the radial first trace and the angular phase leaves a
scalar factor whose logarithm has a quadratic approximation and
whose modulus is bounded by the retained chart energy. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "V" => (J×(F×F)→ℝ)
local notation "X" => HermitianMatrixCoordinates (k+1)

def crossoverBulkScalarAngularPhase (anchor : U) (Z : V) : ℂ :=
  (((k+1:ℂ)/2)*(-Complex.I))*(∑ i,(crossoverCenterPhysicalAngularLog anchor Z i).trace)

def crossoverBulkNormalizedScalarFactor (a : ℂ) (x : J→X) (anchor : U) (Z : V) (S : J→M) : ℂ :=
  let u := ginibreClosedHeightReadout anchor (crossoverCompactDecodedChartIncrements Z)
  let R (i : J) := S i-ginibreRingRadialShift (fun _ ↦ a) u i
  let D := ginibreRingGaugedAugmented (crossoverCenterPhysicalBackward x) (crossoverCenterPhysicalForward x) R u a
  D.det/(ginibreRingGaugedAugmentedFlat l (k+1) a).det/
    Complex.exp (crossoverBulkShiftedScalarFirstTrace a S+crossoverBulkScalarAngularPhase anchor Z)

set_option maxHeartbeats 6500000 in
theorem exists_crossoverBulkNormalizedScalarFactor_log_control {δ : ℝ} (hδ : 0<δ) :
    ∃ C H ε : ℝ,0≤C ∧ 0≤H ∧ 0<ε ∧ ∀ (l : ℕ),3≤l+1 →
      ∀ (a : ℂ),δ≤1-‖a‖^2 → ∀ (x : Fin (l+1)→X) (anchor : U)
      (Z : Fin (l+1)×(F×F)→ℝ) (S : Fin (l+1)→M) (r : Fin (l+1)→ℝ) {ρ : ℝ},
      0≤ρ → ρ≤ε → (∀ i,0≤r i ∧ r i≤ρ) →
      ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements Z)=1 →
      ginibreOrderedFinProduct (ginibreFrameTriangularUnit ∘ x)=1 →
      (∀ i,‖S i-1‖≤r i) →
      let Y := crossoverCenterPhysicalAngularLog anchor Z
      (∀ i,‖Y i‖≤r i ∧ ‖Y ((finRotate (l+1)).symm i)‖≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x ((finRotate (l+1)).symm i))≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x i)≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x (finRotate (l+1) i))≤r i) →
      let u := ginibreClosedHeightReadout anchor (crossoverCompactDecodedChartIncrements Z)
      let f := crossoverBulkNormalizedScalarFactor a x anchor Z S
      ∃ z : ℂ,f=Complex.exp z ∧ ‖z-crossoverBulkShiftedScalarQuadratic a x S Y u‖≤C*ρ*∑ i,(r i)^2 ∧
        ‖f‖≤Real.exp (H*∑ i,(r i)^2) := by
  obtain ⟨C,H,ε,hC,hH,hε,hExpand⟩ :=
    exists_crossoverBulkShiftedScalarDeterminant_signed_quadratic_error_withEnergyBound (k:=k) hδ
  refine ⟨C,H,ε,hC,hH,hε,?_⟩
  intro l hl a ha x anchor Z S r ρ hρ hρε hr hZ hx hS Y hY hxPrev hxHere hxNext u f
  obtain ⟨z,hDet,hErr,hSize⟩ :=
    hExpand l hl a ha x anchor Z hZ S r hρ hρε hr hS hY hxPrev hxHere hxNext hx
  let D₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
  let D := ginibreRingGaugedAugmented (crossoverCenterPhysicalBackward x) (crossoverCenterPhysicalForward x)
    (fun i ↦ S i-ginibreRingRadialShift (fun _ ↦ a) u i) u a
  let p := crossoverBulkShiftedScalarFirstTrace a S
  let w := crossoverBulkScalarAngularPhase anchor Z
  have hD₀ : D₀.det≠0 := (isUnit_det_and_l2_norm_ginibreRingGaugedAugmentedFlat (l:=l) (k:=k+1) a hδ ha).1.ne_zero
  have hSign : Complex.exp w=(-1:ℂ)^(((k+1:ℕ):ℤ)*crossoverSourceCircleLoopWinding
      (crossoverSourceCompactDecodedTraceLoop Z hZ)) :=
    exp_crossoverBulkPhysicalAngularTrace_eq_windingSign a anchor Z
      (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha).1 hZ
  have hD : D.det=D₀.det*Complex.exp w*Complex.exp (p+z) := by rw [hSign]; exact hDet
  have hF : f=Complex.exp z := by
    change D.det/D₀.det/Complex.exp (p+w)=_
    rw [hD,mul_assoc,mul_div_cancel_left₀ _ hD₀,← Complex.exp_add,
      show w+(p+z)=z+(p+w) by abel,Complex.exp_add,mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  refine ⟨z,hF,hErr,?_⟩
  rw [hF,Complex.norm_exp]
  exact Real.exp_le_exp.mpr hSize

end NHBandPoisson
