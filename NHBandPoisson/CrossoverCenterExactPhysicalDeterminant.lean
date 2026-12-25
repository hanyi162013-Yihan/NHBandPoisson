module

public import NHBandPoisson.CrossoverCenterPhysicalRadialFactor
public import NHBandPoisson.CrossoverCenterPhysicalUniformDeterminant
public import NHBandPoisson.CrossoverSourceCompactWindingWeighted

/-! The finite centered special determinant splits into the Wishart
weight, exact compact phase, left-edge ratio and calibrated border. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "X" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "V" => (J×(F×F)→ℝ)

theorem crossoverCenterPhysicalEdgeRatio_leftLog_eq_flatPhase_mul
    (x : J→HermitianMatrixCoordinates (k+1)) (u₀ : U) (Z : V) :
    let Y := crossoverCenterPhysicalAngularLog u₀ Z
    crossoverCenterPhysicalEdgeRatio x Y =
      crossoverSourceCompactFlatPhase 0 Z*crossoverCenterPhysicalEdgeRatioPhaseRemoved x Y := by
  intro Y
  let G := ginibreFlatAugmentedSiteEdge (l+1) 0
  have hG : IsUnit G.det := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
    (by norm_num : (0:ℝ)<1) (by simp)).1
  have hTrace (i : J) : (((ginibreCyclicCoordinateMatrix Z i).trace.re:ℝ):ℂ)=(Y i).trace := by
    rw [show (Y i).trace=(ginibreCyclicCoordinateMatrix Z i).trace from trace_crossoverCenterPhysicalAngularLog u₀ Z i]
    apply Complex.ext
    · rw [Complex.ofReal_re]
    · rw [Complex.ofReal_im,ginibreHermitian_trace_im_eq_zero _ (isHermitian_ginibreCyclicCoordinateMatrix Z i)]
  unfold crossoverSourceCompactFlatPhase crossoverCenterPhysicalEdgeRatioPhaseRemoved
  rw [ginibreFlatAngularTraceCoefficient_eq_half (k+1) 0 hG]
  simp only [hTrace]
  field_simp [Complex.exp_ne_zero]

set_option maxHeartbeats 5400000 in
theorem ginibreRingSpecialRadialFactor_normalized_eq_centerPhysicalFactors
    (hl : 3≤l+1) (x : X) (u₀ : U) (Z : V)
    (hZ : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements Z)=1)
    (R : J→M) (D : F→ℂ) (B : M) (W : ℝ)
    (V₀ : Matrix (J×F) (Fin ((k+1)*l)) ℂ) (hV : V₀ᴴ*V₀=1) :
    let y := ginibreClosedHeightReadout u₀ (crossoverCompactDecodedChartIncrements Z)
    let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let g := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x)
      (ginibrePhysicalFrameForward x) R y 0
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    IsUnit g.det → V₀*V₀ᴴ+Q*Qᴴ=1 →
    let X₀ := ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout x)
    ginibreRingSpecialRadialFactor (fun i ↦ (σ:ℂ)*D i) ((σ:ℂ) • B) Q V₀ R y/
        (ginibreTangentFourierDeterminant l 0:ℂ)^Fintype.card (F×F) =
      (∏ i : J,(R i).det^(k+1))*crossoverSourceCompactFlatPhase 0 Z*
        crossoverCenterPhysicalEdgeRatioPhaseRemoved X₀ (crossoverCenterPhysicalAngularLog u₀ Z)*
        crossoverCenterPhysicalBorderDeterminant x y R W (Matrix.diagonal D) B := by
  intro y σ g Q hg hProj X₀
  let s : ℂ := Real.sqrt (3/2:ℝ)
  let P := crossoverPhysicalBalancedFrame (ginibreFramePhysicalPrefix x) y s
  have hs : s≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hP : IsUnit P.det := crossoverPhysicalBalancedFrame_det_isUnit _ (ginibreFramePhysicalPrefix_isUnit_det x) y hs
  have hz : Matrix.diagonal (fun i ↦ (σ:ℂ)*D i)=
      (0:ℂ) • (1:M)+(σ:ℂ) • Matrix.diagonal D := by
    rw [zero_smul,zero_add]
    exact Matrix.diagonal_smul (σ:ℂ) D
  have hFactor := ginibreRingSpecialRadialFactor_normalized_eq_calibratedBorder hl 0 (by simp)
    (fun i ↦ (σ:ℂ)*D i) x R y ((σ:ℂ) • B) (Matrix.diagonal D) σ hz V₀ hV P hP s hs hProj hg
  simp only [norm_zero,zero_pow (by decide : 2≠0),zero_smul,zero_add,sub_zero,Complex.ofReal_one] at hFactor
  rw [hFactor]
  have hBorder : (1+crossoverCalibratedBorder 1 s P
    (crossoverPhysicalGaugedBorderNormalized x y g
      (ginibreRingResidualBySite Q ((σ:ℂ) • B) (Matrix.diagonal D) σ*ginibreRingCutAmplitudeTransfer Q))).det =
      crossoverCenterPhysicalBorderDeterminant x y R W (Matrix.diagonal D) B := rfl
  rw [hBorder,show (ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x)
    (ginibrePhysicalFrameForward x) R y 0).det/(ginibreRingGaugedAugmentedFlat l (k+1) 0).det=
      (∏ i : J,(R i).det^(k+1))*crossoverCenterPhysicalEdgeRatio X₀ (crossoverCenterPhysicalAngularLog u₀ Z)
    from ginibreRingGaugedAugmented_center_div_flat_eq_leftLog x u₀ Z hZ R,
    crossoverCenterPhysicalEdgeRatio_leftLog_eq_flatPhase_mul]
  ring

end NHBandPoisson
