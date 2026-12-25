module

public import NHBandPoisson.CrossoverCenterRetainedOrdinaryMeasure
public import NHBandPoisson.CrossoverCenterExactRegularPin
public import NHBandPoisson.CrossoverCenterMarkedIntegrand

/-! The retained ordinary density is the absolute factor in the exact
finite pin. The remaining phase, source, border, and left edge agree
with the bounded test when the three scalar cutoffs are inactive. -/

@[expose] public noncomputable section

open Matrix Set
open scoped ENNReal BigOperators Matrix.Norms.L2Operator ComplexOrder BoundedContinuousFunction

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "V[" k "," l "]" => (J[l]×(F[k]×F[k])→ℝ)
local notation "Normal[" k "," l "]" => Matrix (J[l]×F[k]) (Fin ((k+1)*l)) ℂ

theorem ginibreProductExponential_eq_crossoverCompactDecodedChartIncrements
    {k l : ℕ} (Z : J[l] × (Fin k × Fin k) → ℝ) :
    ginibreProductExponential Z=crossoverCompactDecodedChartIncrements Z := by
  funext i
  exact Subtype.ext rfl

set_option maxHeartbeats 7800000 in
theorem exists_crossoverSpatialPhysicalPinWeight_eq_retainedOrdinaryDensity (k : ℕ)
    {H : ℝ} (hH : 0<H) :
    ∃ r>0, ∀ {l W : ℕ}, 3≤l+1 → k+1≤W →
      ∀ (x : X[k,l]) (a : G[k]) (Z : V[k,l]) (R : J[l]→M[k])
        (d : F[k]→ℂ) (A : M[k]) (U : Normal[k,l]) (r₀ b : ℝ),
        let γ := crossoverCompactDecodedChartIncrements Z
        let Y := ginibreClosedHeightReadout a γ
        ginibreOrderedFinProduct γ=1 →
        γ∈crossoverCenterPhysicalAngularChart k l r₀ b →
        (∀ i, (R i).PosSemidef) →
        Uᴴ*U=1 →
        (let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
         U*Uᴴ+Q*Qᴴ=1) →
        (∀ i, ‖ginibreFrameAnchoredPrefix x i‖≤H ∧ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖≤H) →
        (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤r ∧
          ‖ginibreCyclicCoordinateMatrix Z i‖≤r ∧ ‖R i-1‖≤r) →
        let φ := ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm W 0
          (ginibreCyclicCoordinateMatrix Z)
        let p := compactPhaseCharacter 1 φ.im * crossoverSourceCompactFlatPhase 0 Z
        let e := crossoverCenterPhysicalEdgeRatioPhaseRemoved
          (ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout x)) (crossoverCenterPhysicalAngularLog a Z)
        let S := crossoverCenterOrdinaryAngularFactor d ((l+1:ℝ)*W) (W-(k+1)) R Y *
          (Real.exp (-crossoverSourcePositiveFiniteCost W A x):ℂ)
        let B := crossoverCenterPhysicalBorderDeterminant x Y R (W:ℝ) (Matrix.diagonal d) A
        let D := (crossoverCenterRetainedOrdinaryDensity k l W r₀ b (R,Y)).toReal
        let T := (crossoverCenterWishartFieldDetPower (k+1) R).toReal
        crossoverSpatialPhysicalPinWeight W x U d A 0 R Y = D • (T • (p*(S*B)*e)) := by
  obtain ⟨s,hs,Hpin⟩ := exists_crossoverSpatialPhysicalPinWeight_eq_centerChart k hH
  obtain ⟨b₀,hb₀,Hφ⟩ := exists_ginibreRingRadialAngularFactor_prod_eq_centerAction k
  let r := min s (b₀/(k+1:ℝ))
  have hr : 0<r := lt_min hs (by positivity)
  refine ⟨r,hr,?_⟩
  intro l W hL hW x a Z R d A U r₀ b γ Y hZ hChart hR hU hProject hFrame hSmall φ p e S B D T
  have hOp (i : J[l]) : ginibreMatrixOperatorNorm (ginibreCyclicCoordinateMatrix Z i)≤b₀ := by
    refine (ginibreMatrixOperatorNorm_le_l2_on_rank _).trans
      ((mul_le_mul_of_nonneg_left ((hSmall i).2.1.trans (min_le_right _ _)) (by positivity)).trans_eq ?_)
    field_simp
  have hAction := Hφ hL hW a Z hZ hOp
  have hΦ : Real.exp φ.re = ∏ i, ‖(crossoverCompactAngularSiteOfIncrements γ i).det‖^(W-(k+1)) := by
    rw [← Complex.norm_exp, ← hAction,norm_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [norm_pow,ginibreRingRadialAngularFactor_eq_crossoverCompactIncrements hL Y i]
    have hInc : ginibreRingAngularIncrement Y=γ := funext (ginibreRingAngularIncrement_eq_of_closedChart a Z hZ)
    rw [hInc]
  have hD : D = (crossoverCenterWishartFieldDetPower (W-(k+1)) R).toReal * Real.exp φ.re := by
    unfold D crossoverCenterRetainedOrdinaryDensity
    rw [ginibreCyclicHeightIncrements_readout a γ hZ,indicator_of_mem hChart,← hΦ,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hPin := Hpin hL hW x a Z R d A U hZ hR hU hProject hFrame
    (fun i ↦ ⟨(hSmall i).1.trans (min_le_left _ _),
      (hSmall i).2.1.trans (min_le_left _ _),(hSmall i).2.2.trans (min_le_left _ _)⟩)
  dsimp only at hPin
  rw [hPin,hD,Complex.real_smul,Complex.real_smul,Complex.ofReal_mul]
  unfold p T e S B Y γ φ
  ring

end NHBandPoisson
