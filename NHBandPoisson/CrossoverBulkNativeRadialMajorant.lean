module

public import NHBandPoisson.CrossoverBulkDamagedRadialSite
public import NHBandPoisson.GinibreRadialTiltNormalization
public import NHBandPoisson.CrossoverPhysicalSpatialKernelContinuity

/-! The native polar measure at an angular defect is dominated by a
translated rectangular Wishart law with the angular loss retained. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal BigOperators Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {k l : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)
local notation "J" => Fin (l+1)
local notation "H" => HermitianMatrixCoordinates k

set_option maxHeartbeats 4600000 in
theorem lintegral_crossoverBulkNativeRadialSite_le (hL : 3≤l+1) (n : ℕ) {w : ℝ} (hw : 0<w)
    (z : Fin k→ℂ) (Y : J→U) (i : J) {e qMax r c : ℝ} (he : 0≤e) (hz : ∀ i,‖z i‖≤e)
    (heq : e^2≤qMax) (hr : 0<r) (hrq : 2*r≤1-qMax) (hc : 0≤c)
    (hc' : c≤ginibreRingRadialAngularRate k r qMax) (f : M→ℝ≥0∞) (hf : Measurable f) :
    let Δ := ((e^2:ℝ):ℂ) • (1:M)
    let g := ginibreRingAngularGap Y i
    (∫⁻ R : M, ENNReal.ofReal (‖ginibreRingOrdinaryRedistributedFactor z (fun _ ↦ R) Y i‖^n)*f (R+Δ)
      ∂ginibreScaledWishartLaw w k k) ≤
      ginibreWishartTiltMass w k n * ENNReal.ofReal (Real.exp (w*(k:ℝ)*e^2-c*(n:ℝ)*g)) *
        ∫⁻ A,crossoverBulkDamagedRadialPenalty n r c A*f A ∂ginibreScaledWishartLaw w (k+n) k := by
  intro Δ g
  let C := ginibreScaledWishartDensityConstant w k n
  let m := ginibreWishartTiltMass w k n
  let I (R : M) := ENNReal.ofReal (‖ginibreRingOrdinaryRedistributedFactor z (fun _ ↦ R) Y i‖^n)*f (R+Δ)
  have hContinuous : Continuous (fun R : M ↦ ginibreRingOrdinaryRedistributedFactor z (fun _ ↦ R) Y i) := by
    unfold ginibreRingOrdinaryRedistributedFactor ginibreFormalOrdinaryMatrix
    exact (continuous_const.matrix_fromBlocks
      ((continuous_id.matrix_mul continuous_const).neg) continuous_const continuous_const).matrix_det
  have hI : Measurable I := ((hContinuous.norm.pow n).measurable.ennreal_ofReal).mul
    (hf.comp (measurable_id.add_const _))
  change (∫⁻ R,I R ∂ginibreScaledWishartLaw w (k+0) k) ≤ _
  rw [lintegral_ginibreScaledWishartLaw_eq_density w hw k 0 hI]
  let K (x : H) := ENNReal.ofReal (Real.exp (-w*(hermitianMatrixOfCoordinates x).trace.re)) *
    I (hermitianMatrixOfCoordinates x)
  have hK (x : H) : ginibreScaledWishartWeight w 0 x*I (hermitianMatrixOfCoordinates x) =
      (ginibreRadialCone k 0).indicator K x := by
    by_cases hx : x∈ginibreRadialCone k 0
    · have hPD : (hermitianMatrixOfCoordinates x).PosDef := by
        simpa only [ginibreRadialCone,Set.mem_ofPred_eq,zero_smul,sub_zero] using hx
      simp only [ginibreScaledWishartWeight,ite_eq_left hPD,indicator_of_mem hx,pow_zero,mul_one,K]
    · have hPD : ¬(hermitianMatrixOfCoordinates x).PosDef := by
        simpa only [ginibreRadialCone,Set.mem_ofPred_eq,zero_smul,sub_zero] using hx
      simp only [ginibreScaledWishartWeight,ite_eq_right hPD,indicator_of_notMem hx,zero_mul,Pi.zero_apply]
  simp_rw [hK]
  rw [lintegral_indicator (measurableSet_ginibreRadialCone _ _),← ginibreScaledWishartDensityConstant_mul_tiltMass w hw k n]
  change (C*m)*(∫⁻ x in ginibreRadialCone k 0,K x) ≤ _
  have h : (∫⁻ x in ginibreRadialCone k 0,K x)=
      ∫⁻ x in ginibreRadialCone k 0,
        ENNReal.ofReal (Real.exp (-w*(hermitianMatrixOfCoordinates x).trace.re) *
          ‖ginibreRingOrdinaryRedistributedFactor z (fun _ ↦ hermitianMatrixOfCoordinates x) Y i‖^n) *
          f (hermitianMatrixOfCoordinates x+Δ) := by
    apply lintegral_congr
    intro x
    unfold K I
    rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [h,mul_comm C m,mul_assoc m,mul_assoc m]
  exact mul_le_mul' le_rfl (lintegral_crossoverBulkDamagedRadialSite_le hL n hw z Y i
    he hz heq hr hrq hc hc' f hf)

end NHBandPoisson
