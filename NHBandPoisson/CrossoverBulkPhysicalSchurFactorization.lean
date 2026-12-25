module

public import NHBandPoisson.CrossoverCanonicalCalibratedSchur
public import NHBandPoisson.CrossoverBulkPhysicalSampledComparison
public import NHBandPoisson.CrossoverBulkScalarPhaseReadout

/-! The finite microscopic Schur integrand separates the normalized
scalar determinant, the microscopic radial correction and the physical border. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "V" => J×(F×F)→ℝ
local notation "X" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

set_option maxHeartbeats 6800000 in
theorem ginibreCanonicalShiftedSchurIntegrand_eq_bulkPhysicalFactors
    (hL : 3≤l+1) (a : ℂ) (ha : ‖a‖^2<1) (d : F→ℂ) (hd : (Matrix.diagonal d).trace=0)
    (W : ℝ) (x : X) (R : J→M) (hHerm : ∀ i,(R i).IsHermitian)
    (u₀ : U) (Z : V) (s : FlagLowerEntry (k+1)→ℂ) :
    let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (i : F) := a+(σ:ℂ)*d i
    let y := ginibreClosedHeightReadout u₀ (crossoverCompactDecodedChartIncrements Z)
    let A := schurFlagUpperOfSpectral d s
    let G (f : F→ℂ) := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x)
      (ginibrePhysicalFrameForward x) (fun i ↦ R i-ginibreRingRadialShift f y i) y a
    IsUnit (G z).det → IsUnit (G (fun _ ↦ a)).det →
    ginibreCanonicalShiftedSchurIntegrand a z W x R y ((σ:ℂ) • s)=
      (Real.exp (crossoverSourcePositiveShiftedExponent W a A x):ℂ)*
        ((G z).det/(G (fun _ ↦ a)).det)*
        (Real.exp (crossoverBulkShiftedScalarFirstTrace a R).re:ℂ)*
        Complex.exp (crossoverBulkScalarAngularPhase u₀ Z)*
        crossoverBulkNormalizedScalarFactor a (ginibreFrameClosedTangentField x) u₀ Z R*
        crossoverBulkPhysicalBorderDeterminant a z x y R W (Matrix.diagonal d) A := by
  intro σ z y A G hG hG₀
  let r : ℝ := 1-‖a‖^2
  let u : ℂ := Real.sqrt ((3/2)*r)
  have hU : u≠0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr ha))).ne'
  have hWeight := ginibreCanonicalShiftedSchurIntegrand_eq_calibrated hL a ha d hd W x R y s hU hG
  let P := crossoverBulkPhysicalBorderDeterminant a z x y R W (Matrix.diagonal d) A
  let G₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
  change ginibreCanonicalShiftedSchurIntegrand a z W x R y ((σ:ℂ) • s)=
    (Real.exp (crossoverSourcePositiveShiftedExponent W a A x):ℂ)*(((G z).det/G₀.det)*P) at hWeight
  have hBack : crossoverCenterPhysicalBackward (ginibreFrameClosedTangentField x)=
      ginibrePhysicalFrameBackward x :=
    funext fun i ↦ (ginibreFramePhysicalPrefix_relative_fields x i).1.symm
  have hForward : crossoverCenterPhysicalForward (ginibreFrameClosedTangentField x)=
      ginibrePhysicalFrameForward x :=
    funext fun i ↦ (ginibreFramePhysicalPrefix_relative_fields x i).2.symm
  have hScalar := crossoverBulkShiftedScalarRatio_eq_radial_mul_phase_mul_normalized
    a ha (ginibreFrameClosedTangentField x) u₀ Z R hHerm
  dsimp only at hScalar
  rw [hBack,hForward] at hScalar
  change (G (fun _ ↦ a)).det/G₀.det=_ at hScalar
  rw [hWeight,show (G z).det/G₀.det=
      ((G z).det/(G (fun _ ↦ a)).det)*((G (fun _ ↦ a)).det/G₀.det) by
        rw [div_mul_div_comm,mul_comm ((G (fun _ ↦ a)).det) G₀.det,
          mul_div_mul_right _ _ hG₀.ne_zero],hScalar]
  ring

end NHBandPoisson
