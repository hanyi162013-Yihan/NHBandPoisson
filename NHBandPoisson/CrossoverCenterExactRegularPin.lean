module

public import NHBandPoisson.CrossoverCenterExactAngularAction
public import NHBandPoisson.CrossoverCenterPhysicalSampledComparison
public import NHBandPoisson.CrossoverSpatialPhysicalRegularChart
public import NHBandPoisson.GinibreMatrixNormComparison
public import NHBandPoisson.CrossoverCenterTruePhysicalDeterminantProbability

/-! The untruncated finite regular Schur pin on a common small chart
is the radial powers times the exact compact likelihood factors and
the physical marked determinant. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "V[" k "," l "]" => J[l]×(F[k]×F[k])→ℝ
local notation "Normal[" k "," l "]" => Matrix (J[l]×F[k]) (Fin ((k+1)*l)) ℂ

theorem complexExp_eq_re_mul_compactPhaseCharacter (z : ℂ) :
    Complex.exp z = (Real.exp z.re:ℂ) * compactPhaseCharacter 1 z.im := by
  rw [compactPhaseCharacter,one_mul,Complex.ofReal_exp,← Complex.exp_add,mul_comm Complex.I]
  exact congrArg Complex.exp (Complex.re_add_im z).symm

theorem ginibreMatrixOperatorNorm_le_l2_on_rank {k : ℕ} (M₀ : M[k]) :
    ginibreMatrixOperatorNorm M₀ ≤ (k+1:ℝ)*‖M₀‖ := by
  exact (ginibreMatrixOperatorNorm_le M₀).trans (by
    rw [Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (ginibreRadialEntryNorm_le_l2 _) (by positivity))

set_option maxHeartbeats 5200000 in
theorem exists_crossoverSpatialPhysicalPinWeight_eq_centerChart (k : ℕ) {H : ℝ} (hH : 0 < H) :
    ∃ r > 0, ∀ {l W : ℕ}, 3≤l+1 → k+1≤W →
      ∀ (x : X[k,l]) (a : G[k]) (Z : V[k,l]) (R : J[l]→M[k])
        (d : F[k]→ℂ) (A : M[k]) (U : Normal[k,l]),
        ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements Z) = 1 →
        (∀ i,(R i).PosSemidef) →
        Uᴴ*U = 1 →
        (let Q := ginibreRingFrameNormalScale l •
          ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
         U*Uᴴ+Q*Qᴴ = 1) →
        (∀ i,‖ginibreFrameAnchoredPrefix x i‖ ≤ H ∧ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖ ≤ H) →
        (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ r ∧
          ‖ginibreCyclicCoordinateMatrix Z i‖ ≤ r ∧ ‖R i-1‖ ≤ r) →
        let Y := ginibreClosedHeightReadout a (crossoverCompactDecodedChartIncrements Z)
        let φ := ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm W 0
          (ginibreCyclicCoordinateMatrix Z)
        let e := crossoverCenterPhysicalEdgeRatioPhaseRemoved
          (ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout x))
          (crossoverCenterPhysicalAngularLog a Z)
        let S := crossoverCenterOrdinaryAngularFactor d ((l+1:ℝ)*W) (W-(k+1)) R Y *
          (Real.exp (-crossoverSourcePositiveFiniteCost (W:ℝ) A x):ℂ)
        crossoverSpatialPhysicalPinWeight W x U d A 0 R Y =
          ((crossoverCenterWishartFieldDetPower (W-(k+1)) R).toReal:ℂ) *
          ((crossoverCenterWishartFieldDetPower (k+1) R).toReal:ℂ) *
          (Real.exp φ.re:ℂ) *
            (compactPhaseCharacter 1 φ.im * crossoverSourceCompactFlatPhase 0 Z * S *
              crossoverCenterPhysicalBorderDeterminant x Y R (W:ℝ) (Matrix.diagonal d) A * e) := by
  obtain ⟨δ,U₀,C,E,hδ,hU₀,hC,hE,hChart⟩ := exists_crossoverSpatialPhysicalRegularChart k hH
  obtain ⟨b,hb,hExp⟩ := exists_ginibreRingRadialAngularFactor_prod_eq_centerAction k
  let m := Real.exp 1+2
  let r := min 1 (min (δ/m) (b/(k+1:ℝ)))
  have hm : 1≤m := by unfold m; linarith [Real.exp_nonneg 1]
  have hr : 0<r := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  refine ⟨r,hr,?_⟩
  intro l W hl hW x a Z R d A U hZ hR hU hProj hHeight hStep Y φ e S
  have hr₁ : r≤1 := min_le_left _ _
  have hrδ : m*r≤δ := by
    have h := (min_le_right 1 (min (δ/m) (b/(k+1:ℝ)))).trans (min_le_left _ _)
    calc
      _ ≤ m*(δ/m) := mul_le_mul_of_nonneg_left h (zero_le_one.trans hm)
      _ = _ := by field_simp
  have hr' : r≤m*r := (one_mul r).symm.trans_le (mul_le_mul_of_nonneg_right hm hr.le)
  have hrb : (k+1:ℝ)*r≤b := by
    have h := (min_le_right 1 (min (δ/m) (b/(k+1:ℝ)))).trans (min_le_right _ _)
    calc
      _ ≤ (k+1:ℝ)*(b/(k+1:ℝ)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp
  have hLog i : ginibreMatrixOperatorNorm (ginibreCyclicCoordinateMatrix Z i)≤b :=
    ((ginibreMatrixOperatorNorm_le_l2_on_rank _).trans (mul_le_mul_of_nonneg_left
      (hStep i).2.1 (by positivity))).trans hrb
  have hAngular (i : J[l]) : ‖(Y (finRotate (l+1) i)).val-(Y i).val‖≤m*r := by
    rw [show ‖(Y (finRotate (l+1) i)).val-(Y i).val‖ =
      ‖(crossoverCompactDecodedChartIncrements Z i).val-1‖ from
      norm_ginibreClosedHeightReadout_rotate_sub a _ hZ i]
    let T := ginibreCyclicCoordinateMatrix Z i
    have hT : ‖Complex.I • T‖=‖T‖ := by rw [norm_smul,Complex.norm_I,one_mul]
    change ‖ginibreMatrixExponential (Complex.I • T)-1‖≤m*r
    refine (norm_ginibreMatrixExponential_sub_one_le_l2 _ (hT.trans_le ((hStep i).2.1.trans hr₁))).trans ?_
    rw [hT]
    exact mul_le_mul_of_nonneg_left (hStep i).2.1 (zero_le_one.trans hm)
  obtain ⟨hG,_,hUnits⟩ := hChart hl x R Y (s:=m*r) (by positivity) hrδ hHeight
    (fun i ↦ (hStep i).1.trans hr') (fun i ↦ (hStep i).2.2.trans hr') hAngular
  have hLocal (i : J[l]) : IsUnit (ginibreRingRadialAngularFactor Y i).det ∧ IsUnit (R i).det := by
    refine ⟨?_,(hUnits i).1⟩
    rw [ginibreRingRadialAngularFactor,Matrix.det_mul]
    have hY := congrArg Matrix.det (complexUnitary_conjTranspose_mul (Y i))
    rw [Matrix.det_mul,Matrix.det_one] at hY
    have hYu : IsUnit (Y i).val.det := isUnit_of_mul_isUnit_right (by rw [hY]; exact isUnit_one)
    exact (hUnits i).2.1.mul hYu
  rw [crossoverSpatialPhysicalPinWeight_center_eq_exactFactors hl W x a Z hZ R d A U hU hLocal hG hProj]
  rw [hExp hl hW a Z hZ hLog,
    ← (coe_toReal_crossoverCenterWishartFieldDetPower_eq R hR (W-(k+1))).2,
    ← (coe_toReal_crossoverCenterWishartFieldDetPower_eq R hR (k+1)).2]
  have hφ : Complex.exp (ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm W 0
      (ginibreCyclicCoordinateMatrix Z)) = (Real.exp φ.re:ℂ)*compactPhaseCharacter 1 φ.im :=
    complexExp_eq_re_mul_compactPhaseCharacter φ
  rw [hφ]
  change (Real.exp φ.re:ℂ)*compactPhaseCharacter 1 φ.im * _ * _ * S * _ * e * _ = _
  ring

end NHBandPoisson
