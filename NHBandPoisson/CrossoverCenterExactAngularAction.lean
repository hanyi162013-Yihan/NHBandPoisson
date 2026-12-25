module

public import NHBandPoisson.CrossoverCenterExactPhysicalSource
public import NHBandPoisson.CrossoverAngularPairQuarticBound
public import NHBandPoisson.CrossoverSpatialPhysicalPinMeasurability
public import NHBandPoisson.CrossoverCenterWishartTiltedTube

/-! Identify the zero-source factors in the finite pin with the chart
action and the real Wishart density. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal ComplexOrder

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "V" => J×(F×F)→ℝ
local notation "X" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "Normal" => Matrix (J×F) (Fin ((k+1)*l)) ℂ

theorem ginibreRingAngularIncrement_eq_of_closedChart
    (a : G) (Z : V) (hZ : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements Z) = 1) (i : J) :
    ginibreRingAngularIncrement (ginibreClosedHeightReadout a (crossoverCompactDecodedChartIncrements Z)) i =
      crossoverCompactDecodedChartIncrements Z i := by
  unfold ginibreRingAngularIncrement
  rw [ginibreClosedHeightReadout_rotate a _ hZ i,inv_mul_cancel_left]

theorem ginibreRingRadialAngularFactor_eq_centerChart (hl : 3 ≤ l+1)
    (a : G) (Z : V) (hZ : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements Z) = 1) (i : J) :
    ginibreRingRadialAngularFactor (ginibreClosedHeightReadout a (crossoverCompactDecodedChartIncrements Z)) i =
      ginibreOrdinaryAngularSiteMatrix (ginibreCyclicCoordinateMatrix Z ((finRotate (l+1)).symm i))
        (ginibreCyclicCoordinateMatrix Z i) :=
  ginibreRingRadialAngularFactor_eq_exponential_of_pair hl _ _ _ _
    (isHermitian_ginibreCyclicCoordinateMatrix Z _) (isHermitian_ginibreCyclicCoordinateMatrix Z _)
    (ginibreRingAngularIncrement_eq_of_closedChart a Z hZ _)
    (ginibreRingAngularIncrement_eq_of_closedChart a Z hZ _)

open scoped Matrix.Norms.Operator in
set_option maxHeartbeats 3800000 in
theorem exists_ginibreRingRadialAngularFactor_prod_eq_centerAction (k : ℕ) :
    ∃ r > 0, ∀ {l W : ℕ}, 3 ≤ l+1 → k+1 ≤ W →
      ∀ (a : ComplexUnitary (Fin (k+1))) (Z : (Fin (l+1) × (Fin (k+1) × Fin (k+1))) → ℝ),
        ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements Z) = 1 →
        (∀ i, ‖ginibreCyclicCoordinateMatrix Z i‖ ≤ r) →
        (∏ i, (ginibreRingRadialAngularFactor
          (ginibreClosedHeightReadout a (crossoverCompactDecodedChartIncrements Z)) i).det^(W-(k+1))) =
        Complex.exp (ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm W 0
          (ginibreCyclicCoordinateMatrix Z)) := by
  obtain ⟨r,hr,hExp⟩ := exists_exp_ginibreCyclicOrdinaryAngularAction_eq (k+1)
  refine ⟨r,hr,?_⟩
  intro l W hl hW a Z hZ hR
  rw [hExp (finRotate (l+1)).symm W hW 0 _ hR]
  simp only [Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [ginibreRingRadialAngularFactor_eq_centerChart hl a Z hZ]

theorem coe_toReal_crossoverCenterWishartFieldDetPower_eq
    {S : Type*} [Fintype S] (R : S → M) (hR : ∀ i,(R i).PosSemidef) (p : ℕ) :
    (crossoverCenterWishartFieldDetPower p R).toReal = (∏ i, (R i).det.re^p) ∧
    ((crossoverCenterWishartFieldDetPower p R).toReal:ℂ) = ∏ i, (R i).det^p := by
  have hPos (i : S) : 0 ≤ (R i).det.re := (Complex.nonneg_iff.mp (hR i).det_nonneg).1
  have hD (i : S) : ((R i).det.re:ℂ) = (R i).det := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
    · rw [Complex.ofReal_im,(Complex.nonneg_iff.mp (hR i).det_nonneg).2]
  have hReal : (crossoverCenterWishartFieldDetPower p R).toReal = (∏ i, (R i).det.re^p) := by
    unfold crossoverCenterWishartFieldDetPower
    rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (pow_nonneg (hPos i) _)
  refine ⟨hReal,?_⟩
  rw [hReal,Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Complex.ofReal_pow,hD i]

open scoped Matrix.Norms.L2Operator in
theorem measurable_crossoverCenterOrdinaryAngularFactor (d : F→ℂ) (N : ℝ) (n : ℕ) :
    Measurable (fun z : (J→M) × (J→G) ↦ crossoverCenterOrdinaryAngularFactor d N n z.1 z.2) := by
  unfold crossoverCenterOrdinaryAngularFactor
  apply Finset.measurable_prod
  intro i _
  exact ((continuous_ginibreRingOrdinaryRedistributedFactor _ i).measurable.div
    (continuous_ginibreRingOrdinaryRedistributedFactor _ i).measurable).pow_const _

end NHBandPoisson
