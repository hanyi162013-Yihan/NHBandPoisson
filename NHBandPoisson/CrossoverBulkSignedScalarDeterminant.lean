module

public import NHBandPoisson.CrossoverBulkExtensiveQuadratic
public import NHBandPoisson.CrossoverCenterPhysicalAngularReadout
public import NHBandPoisson.CrossoverSourceCompactTraceWindingSign

/-! The quadratic expansion of the physical shifted scalar
determinant has the exact sign of the compact determinant winding. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "U" => ComplexUnitary F
local notation "V[" l "]" => (J[l]×(F×F)→ℝ)
local notation "X" => HermitianMatrixCoordinates (k+1)

def crossoverBulkShiftedScalarFirstTrace (a : ℂ) (S : J[l]→M) : ℂ :=
  let G := ginibreFlatAugmentedSiteEdge (l+1) a
  ((k+1:ℂ)*G⁻¹ (.inl 0) (.inl 0))*∑ i,(S i-1).trace

def crossoverBulkShiftedScalarQuadratic (a : ℂ) (x : J[l]→X) (S Y : J[l]→M)
    (u : J[l]→U) : ℂ :=
  let g := crossoverCenterPhysicalBackward x
  let h := crossoverCenterPhysicalForward x
  let R (i : J[l]) := S i-ginibreRingRadialShift (fun _ ↦ a) u i
  let R₁ := crossoverBulkScalarRadialLinear (‖a‖^2) S Y
  let R₂ := crossoverBulkScalarRadialQuadratic (‖a‖^2) Y
  let T := ginibreRingScalarDeterminantTerms a R R₁ (crossoverCenterPhysicalAngular Y) (fun i ↦ (-Complex.I) • Y i)
    (fun i ↦ ginibreSpecialActualBlocks (g i) (h i))
    (fun i ↦ crossoverBulkPhysicalSpecialLinear (x ((finRotate (l+1)).symm i)) (x i))
  crossoverEdgeTraceLogCoefficient (ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:P))
    (∑ j,(T j).linear)
    (∑ j,(T j).quadratic (crossoverBulkPhysicalTensorLeftQuadratic x j)
      (crossoverBulkPhysicalTensorRightQuadratic Y R₂ j))

theorem exp_crossoverBulkPhysicalAngularTrace_eq_windingSign (a : ℂ) (anchor : U) (Z : V[l])
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (hZ : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements Z)=1) :
    Complex.exp ((((k+1:ℂ)/2)*(-Complex.I))*(∑ i,(crossoverCenterPhysicalAngularLog anchor Z i).trace))=
      (-1:ℂ)^(((k+1:ℕ):ℤ)*crossoverSourceCircleLoopWinding
        (crossoverSourceCompactDecodedTraceLoop Z hZ)) := by
  have h := exp_crossoverSourceCompactDecodedFlatPhase_eq_windingSign a hA Z hZ
  rw [ginibreFlatAngularTraceCoefficient_eq_half (k+1) a hA] at h
  have hTrace (i : J[l]) :
      (crossoverCenterPhysicalAngularLog anchor Z i).trace=((ginibreCyclicCoordinateMatrix Z i).trace.re:ℂ) := by
    rw [trace_crossoverCenterPhysicalAngularLog]
    apply Complex.ext
    · simp only [Complex.ofReal_re]
    · rw [Complex.ofReal_im,ginibreHermitian_trace_im_eq_zero _
        (isHermitian_ginibreCyclicCoordinateMatrix Z i)]
  simpa only [hTrace,Nat.cast_add,Nat.cast_one] using h

set_option maxHeartbeats 8500000 in
theorem exists_crossoverBulkShiftedScalarDeterminant_signed_quadratic_error_withEnergyBound {δ : ℝ} (hδ : 0<δ) :
    ∃ C H ε : ℝ, 0≤C ∧ 0≤H ∧ 0<ε ∧ ∀ l : ℕ,3≤l+1 → ∀ a : ℂ,δ≤1-‖a‖^2 →
      ∀ (x : J[l]→X) (anchor : U) (Z : V[l])
        (hZ : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements Z)=1)
        (S : J[l]→M) (r : J[l]→ℝ) {ρ : ℝ},
      0≤ρ → ρ≤ε → (∀ i,0≤r i ∧ r i≤ρ) → (∀ i,‖S i-1‖≤r i) →
      let Y := crossoverCenterPhysicalAngularLog anchor Z
      (∀ i,‖Y i‖≤r i ∧ ‖Y ((finRotate (l+1)).symm i)‖≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x ((finRotate (l+1)).symm i))≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x i)≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x (finRotate (l+1) i))≤r i) →
      ginibreOrderedFinProduct (ginibreFrameTriangularUnit ∘ x)=1 →
      let u := ginibreClosedHeightReadout anchor (crossoverCompactDecodedChartIncrements Z)
      let R (i : J[l]) := S i-ginibreRingRadialShift (fun _ ↦ a) u i
      let D := ginibreRingGaugedAugmented (crossoverCenterPhysicalBackward x)
        (crossoverCenterPhysicalForward x) R u a
      let m := crossoverSourceCircleLoopWinding (crossoverSourceCompactDecodedTraceLoop Z hZ)
      ∃ z : ℂ,D.det=(ginibreRingGaugedAugmentedFlat l (k+1) a).det*(-1:ℂ)^(((k+1:ℕ):ℤ)*m)*
          Complex.exp (crossoverBulkShiftedScalarFirstTrace a S+z) ∧
        ‖z-crossoverBulkShiftedScalarQuadratic a x S Y u‖≤C*ρ*∑ i,(r i)^2 ∧
        z.re≤H*∑ i,(r i)^2 := by
  obtain ⟨C,H,ε,hC,hH,hε,hExpand⟩ := exists_crossoverBulkShiftedScalarDeterminant_quadratic_error_withEnergyBound (k:=k) hδ
  refine ⟨C,H,ε,hC,hH,hε,?_⟩
  intro l hl a ha x anchor Z hZ S r ρ hρ hρε hr hS Y hY hxPrev hx hxNext hClosed u R D m
  have hMatch (i : J[l]) : ginibreRingRelativeUnitary u i (finRotate (l+1) i)=
      crossoverCenterPhysicalAngular Y i := (crossoverCenterPhysicalAngular_eq_relativeUnitary anchor Z hZ i).symm
  obtain ⟨z,hDet,hErr,hSize⟩ := hExpand l hl a ha x u S Y r hρ hρε hr hS
    (isHermitian_crossoverCenterPhysicalAngularLog anchor Z) hY hxPrev hx hxNext hClosed hMatch
  let p := crossoverBulkShiftedScalarFirstTrace a S
  let ω := (((k+1:ℂ)/2)*(-Complex.I))*(∑ i,(Y i).trace)
  let Q := crossoverBulkShiftedScalarQuadratic a x S Y u
  change D.det=(ginibreRingGaugedAugmentedFlat l (k+1) a).det*Complex.exp z at hDet
  change ‖z-(p+ω+Q)‖≤_ at hErr
  have hSign : Complex.exp ω=(-1:ℂ)^(((k+1:ℕ):ℤ)*m) :=
    exp_crossoverBulkPhysicalAngularTrace_eq_windingSign a anchor Z
      (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha).1 hZ
  refine ⟨z-(p+ω),?_,?_,?_⟩
  · change D.det=(ginibreRingGaugedAugmentedFlat l (k+1) a).det*(-1:ℂ)^(((k+1:ℕ):ℤ)*m)*
      Complex.exp (p+(z-(p+ω)))
    rw [← hSign,mul_assoc,← Complex.exp_add,show ω+(p+(z-(p+ω)))=z by abel]
    exact hDet
  · change ‖z-(p+ω)-Q‖≤_
    simpa only [sub_sub] using hErr
  · change z.re-(p+ω).re≤H*∑ i,(r i)^2
    exact hSize

set_option maxHeartbeats 8500000 in
theorem exists_crossoverBulkShiftedScalarDeterminant_signed_quadratic_error {δ : ℝ} (hδ : 0<δ) :
    ∃ C ε : ℝ, 0≤C ∧ 0<ε ∧ ∀ l : ℕ,3≤l+1 → ∀ a : ℂ,δ≤1-‖a‖^2 →
      ∀ (x : J[l]→X) (anchor : U) (Z : V[l])
        (hZ : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements Z)=1)
        (S : J[l]→M) (r : J[l]→ℝ) {ρ : ℝ},
      0≤ρ → ρ≤ε → (∀ i,0≤r i ∧ r i≤ρ) → (∀ i,‖S i-1‖≤r i) →
      let Y := crossoverCenterPhysicalAngularLog anchor Z
      (∀ i,‖Y i‖≤r i ∧ ‖Y ((finRotate (l+1)).symm i)‖≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x ((finRotate (l+1)).symm i))≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x i)≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x (finRotate (l+1) i))≤r i) →
      ginibreOrderedFinProduct (ginibreFrameTriangularUnit ∘ x)=1 →
      let u := ginibreClosedHeightReadout anchor (crossoverCompactDecodedChartIncrements Z)
      let R (i : J[l]) := S i-ginibreRingRadialShift (fun _ ↦ a) u i
      let D := ginibreRingGaugedAugmented (crossoverCenterPhysicalBackward x)
        (crossoverCenterPhysicalForward x) R u a
      let m := crossoverSourceCircleLoopWinding (crossoverSourceCompactDecodedTraceLoop Z hZ)
      ∃ z : ℂ,D.det=(ginibreRingGaugedAugmentedFlat l (k+1) a).det*(-1:ℂ)^(((k+1:ℕ):ℤ)*m)*
          Complex.exp (crossoverBulkShiftedScalarFirstTrace a S+z) ∧
        ‖z-crossoverBulkShiftedScalarQuadratic a x S Y u‖≤C*ρ*∑ i,(r i)^2 := by
  obtain ⟨C,H,ε,hC,_,hε,hExpand⟩ :=
    exists_crossoverBulkShiftedScalarDeterminant_signed_quadratic_error_withEnergyBound (k:=k) hδ
  refine ⟨C,ε,hC,hε,?_⟩
  intro l hl a ha x anchor Z hZ S r ρ hρ hρε hr hS Y hY hxp hx hxn hClose u R D m
  obtain ⟨z,hz,hErr,_⟩ := hExpand l hl a ha x anchor Z hZ S r hρ hρε hr hS hY hxp hx hxn hClose
  exact ⟨z,hz,hErr⟩

end NHBandPoisson
