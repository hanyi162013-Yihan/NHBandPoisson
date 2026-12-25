module

public import NHBandPoisson.CrossoverBulkNormalizedScalarFactor
public import NHBandPoisson.CrossoverBulkPhysicalRadialMoment

/-! The normalized scalar factor restores to the physical determinant
by an independent real radial exponential and the exact winding sign. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "V" => (J×(F×F)→ℝ)
local notation "X" => HermitianMatrixCoordinates (k+1)

set_option maxHeartbeats 4500000 in
theorem crossoverBulkShiftedScalarDeterminant_eq_winding_mul_normalized
    {δ : ℝ} (hδ : 0<δ) (a : ℂ) (ha : δ≤1-‖a‖^2)
    (x : J→X) (anchor : U) (Z : V) (S : J→M)
    (hClosed : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements Z)=1)
    (hHerm : ∀ i,(S i).IsHermitian) :
    let u := ginibreClosedHeightReadout anchor (crossoverCompactDecodedChartIncrements Z)
    let R (i : J) := S i-ginibreRingRadialShift (fun _ ↦ a) u i
    let D := ginibreRingGaugedAugmented (crossoverCenterPhysicalBackward x)
      (crossoverCenterPhysicalForward x) R u a
    let p := crossoverBulkShiftedScalarFirstTrace a S
    let m := crossoverSourceCircleLoopWinding (crossoverSourceCompactDecodedTraceLoop Z hClosed)
    D.det=(ginibreRingGaugedAugmentedFlat l (k+1) a).det*(-1:ℂ)^(((k+1:ℕ):ℤ)*m)*
      (Real.exp p.re:ℂ)*crossoverBulkNormalizedScalarFactor a x anchor Z S := by
  intro u R D p m
  let d := (ginibreRingGaugedAugmentedFlat l (k+1) a).det
  let w := crossoverBulkScalarAngularPhase anchor Z
  have hD : d≠0 := (isUnit_det_and_l2_norm_ginibreRingGaugedAugmentedFlat (l:=l) (k:=k+1) a hδ ha).1.ne_zero
  have hp : p=(p.re:ℂ) := by
    have h := crossoverBulkShiftedScalarFirstTrace_eq_radialWeight_mul a (by linarith) S hHerm
    change p=_ at h
    rw [h,Complex.ofReal_re]
  have hPhase : Complex.exp w=(-1:ℂ)^(((k+1:ℕ):ℤ)*m) :=
    exp_crossoverBulkPhysicalAngularTrace_eq_windingSign a anchor Z
      (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha).1 hClosed
  have hExp : Complex.exp p=(Real.exp p.re:ℂ) := by
    conv_lhs => rw [hp,← Complex.ofReal_exp]
  have hF : crossoverBulkNormalizedScalarFactor a x anchor Z S=D.det/d/Complex.exp (p+w) := rfl
  rw [hF,← hPhase,← hExp,show d*Complex.exp w*Complex.exp p=d*Complex.exp (p+w) by
    rw [mul_assoc,← Complex.exp_add,add_comm w p]]
  field_simp [Complex.exp_ne_zero]

end NHBandPoisson
