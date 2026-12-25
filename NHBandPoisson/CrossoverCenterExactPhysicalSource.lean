module

public import NHBandPoisson.CrossoverCenterExactPhysicalDeterminant
public import NHBandPoisson.CrossoverCenterOrdinaryAngularSource
public import NHBandPoisson.CrossoverSourcePositiveFiniteCost
public import NHBandPoisson.CrossoverSpatialPhysicalRegularComparison

/-! The unshifted spatial pin has the ordinary source factors on the
same chart as its exact centered special determinant. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "X" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "V" => J×(F×F)→ℝ
local notation "I" => J×F
local notation "Normal" => Matrix I (Fin ((k+1)*l)) ℂ

theorem ginibreRingSpatialSpecialRadialFactor_const_zero
    (z : F → ℂ) (A : M) (ε : ℝ) (Q : Matrix I F ℂ)
    (U : Normal) (R : J → M) (Y : J → G) :
    ginibreRingSpatialSpecialRadialFactor z (fun _ ↦ A) 0 ε Q U R Y =
      ginibreRingSpecialRadialFactor z A Q U R Y := by
  simp [ginibreRingSpatialSpecialRadialFactor, ginibreRingSpecialRadialFactor,
    ginibreSpatialProjectedFlagMean, ginibreProjectedFlagMean]

theorem ginibreRingOrdinaryRedistributedFactor_center_eq
    (R : J → M) (Y : J → G) (i : J) (h : IsUnit (ginibreRingAngularLower Y i).det) :
    ginibreRingOrdinaryRedistributedFactor (fun _ ↦ 0) R Y i =
      (ginibreRingRadialAngularFactor Y i).det * (R i).det := by
  rw [ginibreRingOrdinaryRedistributedFactor_eq_radialShift _ _ _ _ h]
  simp [ginibreRingRadialShift]

set_option maxHeartbeats 5200000 in
theorem crossoverSpatialPhysicalPinWeight_center_eq_exactFactors
    (hl : 3 ≤ l+1) (W : ℕ) (x : X) (u₀ : G) (Z : V)
    (hZ : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements Z) = 1)
    (R : J → M) (d : F → ℂ) (A : M) (U : Normal) (hU : Uᴴ*U = 1) :
    let Y := ginibreClosedHeightReadout u₀ (crossoverCompactDecodedChartIncrements Z)
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    (∀ i, IsUnit (ginibreRingRadialAngularFactor Y i).det ∧ IsUnit (R i).det) →
    IsUnit (ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x)
      (ginibrePhysicalFrameForward x) R Y 0).det →
    U*Uᴴ+Q*Qᴴ = 1 →
    let n := W-(k+1)
    let N := (l+1:ℝ)*W
    let X₀ := ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout x)
    crossoverSpatialPhysicalPinWeight W x U d A 0 R Y =
      (∏ i, (ginibreRingRadialAngularFactor Y i).det^n) *
      (∏ i, (R i).det^n) * (∏ i, (R i).det^(k+1)) *
      (crossoverCenterOrdinaryAngularFactor d N n R Y *
        (Real.exp (-crossoverSourcePositiveFiniteCost W A x):ℂ)) *
      crossoverSourceCompactFlatPhase 0 Z *
      crossoverCenterPhysicalEdgeRatioPhaseRemoved X₀ (crossoverCenterPhysicalAngularLog u₀ Z) *
      crossoverCenterPhysicalBorderDeterminant x Y R W (Matrix.diagonal d) A := by
  intro Y Q hLocal hG hProj n N X₀
  let σ := (Real.sqrt N)⁻¹
  let z (j : F) := (σ:ℂ) * d j
  have hLower (i : J) : IsUnit (ginibreRingAngularLower Y i).det := by
    have h := (hLocal i).1
    rw [ginibreRingRadialAngularFactor,Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have hOrd : (∏ i, ginibreRingOrdinaryRedistributedFactor z R Y i ^ n) =
      (∏ i, (ginibreRingRadialAngularFactor Y i).det^n) * (∏ i, (R i).det^n) *
        crossoverCenterOrdinaryAngularFactor d N n R Y := by
    unfold crossoverCenterOrdinaryAngularFactor
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← mul_pow, ← ginibreRingOrdinaryRedistributedFactor_center_eq R Y i (hLower i), ← mul_pow]
    have hNZ : ginibreRingOrdinaryRedistributedFactor (fun _ ↦ 0) R Y i ≠ 0 := by
      rw [ginibreRingOrdinaryRedistributedFactor_center_eq R Y i (hLower i)]
      exact mul_ne_zero (hLocal i).1.ne_zero (hLocal i).2.ne_zero
    rw [mul_div_cancel₀ _ hNZ]
    simp only [z,σ,Complex.ofReal_inv]
  have hPos : (W:ℝ) * ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q
      (fun _ ↦ (σ:ℂ) • A) = crossoverSourcePositiveFiniteCost W A x := by
    change (W:ℝ) * ginibreFlagMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q
      ((σ:ℂ) • A) = crossoverSourcePositiveFiniteCost W A x
    rw [← ginibreRingPhysicalSchurCost_eq_flagMeanCost hl x]
    simp only [crossoverSourcePositiveFiniteCost,σ,N,mul_comm]
  have hSpec := ginibreRingSpecialRadialFactor_normalized_eq_centerPhysicalFactors hl x u₀ Z hZ
    R d A (W:ℝ) U hU hG hProj
  change (∏ i, ginibreRingOrdinaryRedistributedFactor
    (fun j ↦ (σ:ℂ)*(d j-(0 : J → ℂ) i)) R Y i ^ n) *
    (Real.exp (-(W:ℝ) * ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q
      (fun i ↦ (σ:ℂ) • (A-(0 : J → ℂ) i • (1:M)))):ℂ) *
    (ginibreRingSpatialSpecialRadialFactor z (fun i ↦ (σ:ℂ) • (A-(0 : J → ℂ) i • (1:M)))
      0 σ Q U R Y / (ginibreTangentFourierDeterminant l 0:ℂ)^Fintype.card (F×F)) = _
  simp only [Pi.zero_apply, zero_smul, sub_zero, neg_mul, ginibreRingSpatialSpecialRadialFactor_const_zero]
  change (∏ i, ginibreRingOrdinaryRedistributedFactor z R Y i^n) * _ * _ = _
  rw [hOrd,hPos,hSpec]
  ring

end NHBandPoisson
