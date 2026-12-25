module

public import NHBandPoisson.CrossoverSpatialOrdinaryMultiplier
public import NHBandPoisson.CrossoverSpatialRegularWeights
public import NHBandPoisson.CrossoverPhysicalSpatialScaleInvariance

/-! The ordinary determinant and pin logarithm evaluated on the actual
block amplitude frame, with its common scale removed. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin (k + 1)
local notation "M" => Matrix F F ℂ
local notation "Q" => Matrix (J × F) F ℂ

theorem ginibreRingAmplitudeActive_gram_eq_weighted_blockRows (V : Q) (i : J) :
    flagConstraintCovariance (ginibreRingAmplitudeActive i) V =
      ∑ j, ginibreRingOrdinaryWeight i j • ((ginibreRingBlockRows V j)ᴴ * ginibreRingBlockRows V j) := by
  rw [flagConstraintCovariance, ginibreRingAmplitudeActive_eq, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : Adjacent i j <;> simp [h, ginibreRingOrdinaryWeight, ginibreRingAmplitudeBlock_crossGram]

def crossoverSpatialOrdinaryRatioBlock (D : M) (a : J → ℂ) (R : J → M)
    (Y : J → ComplexUnitary F) (i : J) : M :=
  let D₀ := D - a i • (1 : M)
  (R i)⁻¹ * D₀ * (ginibreRingAngularLower Y i)⁻¹ * D₀ᴴ * (Y i).valᴴ

def crossoverSpatialPinTrace (B : M) (a : J → ℂ) (V : Q) (i : J) : ℂ :=
  let B₀ := B - a i • (1 : M)
  let S := flagConstraintCovariance (ginibreRingAmplitudeActive i) V
  (B₀ᴴ * (Vᴴ * ginibreRingAmplitudeBlock i * V) * B₀ * S⁻¹).trace

def crossoverSpatialOrdinaryPinLog (n W : ℕ) (t : ℝ) (B D : M) (a : J → ℂ)
    (V : Q) (R : J → M) (Y : J → ComplexUnitary F) : ℂ :=
  crossoverArcOrdinarySourceLog n W t (crossoverSpatialOrdinaryRatioBlock D a R Y)
    (crossoverSpatialPinTrace B a V)

theorem exp_crossoverSpatialOrdinaryPinLog_mul_reference
    (n W : ℕ) (z : F → ℂ) (B D : M) (a : J → ℂ) (ε : ℝ) (hz : Matrix.diagonal z = D)
    (V : Q) (R : J → M) (Y : J → ComplexUnitary F)
    (hR : ∀ i, IsUnit (R i).det) (hY : ∀ i, IsUnit (ginibreRingAngularLower Y i).det)
    (hSmall : ∀ i, ‖((ε ^ 2 : ℝ) : ℂ) • crossoverSpatialOrdinaryRatioBlock D a R Y i‖ ≤ 1 / 2) :
    let w₀ := ∏ i : J, ((ginibreRingRadialAngularFactor Y i).det * (R i).det) ^ n
    let X := ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V
      (fun i => (ε : ℂ) • (B - a i • (1 : M)))
    Complex.exp (crossoverSpatialOrdinaryPinLog n W (ε ^ 2) B D a V R Y) * w₀ =
      (∏ i : J, (ginibreRingOrdinaryRedistributedFactor (fun j => (ε : ℂ) * (z j - a i)) R Y i) ^ n) *
        (Real.exp (-(W : ℝ) * X) : ℂ) :=
  exp_spatialOrdinarySourceLog_mul_reference_eq_pin_weighted n W z B D a ε hz V R Y hR hY hSmall

set_option maxHeartbeats 2700000 in
theorem crossoverSpatialOrdinaryPinLog_bounds_on_regular_chart
    (n W : ℕ) (hW : 0 < W) (hn : n ≤ W) (B D : M) (a : J → ℂ)
    (V : Q) (R : J → M) (Y : J → ComplexUnitary F) {U δ : ℝ} (hU : 1 ≤ U)
    (hTrace : B.trace = D.trace) (hB : ‖B‖ ≤ U) (hD : ‖D‖ ≤ U)
    (hBa : ∀ i, ‖B - a i • (1 : M)‖ ≤ U) (hDa : ∀ i, ‖D - a i • (1 : M)‖ ≤ U)
    (hR : ∀ i, ‖(R i)⁻¹‖ ≤ U) (hY : ∀ i, ‖(ginibreRingAngularLower Y i)⁻¹‖ ≤ U) :
    let t := ((Real.sqrt ((l + 1 : ℝ) * W))⁻¹) ^ 2
    let G (i : J) := (ginibreRingBlockRows V i)ᴴ * ginibreRingBlockRows V i
    let S (i : J) := flagConstraintCovariance (ginibreRingAmplitudeActive i) V
    (∀ i, IsUnit (G i).det) → (∀ i, ‖G i‖ ≤ U) → (∀ i, ‖(S i)⁻¹‖ ≤ U) →
    (∀ i, ‖(R i)⁻¹ - 1‖ + ‖(ginibreRingAngularLower Y i)⁻¹ - (Y i).val‖ +
      ‖(S i)⁻¹ - (G i)⁻¹‖ ≤ δ) → t * U ^ 4 ≤ 1 / 2 →
    let err := (2 * (k + 1 : ℝ) * (U ^ 4) ^ 2 + ((W : ℝ) - (n : ℝ)) * (k + 1 : ℝ) * U ^ 4) / W
    let η (b : J → ℂ) := crossoverSpatialOrdinaryPinLog n W t B D b V R Y
    ‖η 0‖ ≤ 2 * (k + 1 : ℝ) * U ^ 4 + err ∧
    ‖η a‖ ≤ 2 * (k + 1 : ℝ) * U ^ 4 + err ∧
    ‖η a - η 0‖ ≤ 2 * err + 2 * (k + 1 : ℝ) * U ^ 3 * δ := by
  intro t G S hGUnit hG hS hδ hSmall err η
  have ht : 0 ≤ t := by positivity
  have hScale : (W : ℝ) * t * Fintype.card J = 1 := crossoverSpatialMicroscopicScale_sq W hW
  have hRatio (b : J → ℂ) (hb : ∀ i, ‖D - b i • (1 : M)‖ ≤ U) (i : J) :
      ‖crossoverSpatialOrdinaryRatioBlock D b R Y i‖ ≤ U ^ 4 :=
    norm_crossoverSpatialOrdinaryRatioBlock_le _ _ _ (Y i) (hb i) (hR i) (hY i)
  have hPin (b : J → ℂ) (hb : ∀ i, ‖B - b i • (1 : M)‖ ≤ U) (i : J) :
      ‖crossoverSpatialPinTrace B b V i‖ ≤ (k + 1 : ℝ) * U ^ 4 := by
    unfold crossoverSpatialPinTrace
    rw [ginibreRingAmplitudeBlock_crossGram]
    exact norm_crossoverSpatialPinTrace_le _ _ _ (hb i) (hG i) (hS i)
  have hD₀ (i : J) : ‖D - (0 : J → ℂ) i • (1 : M)‖ ≤ U := by simpa using hD
  have hB₀ (i : J) : ‖B - (0 : J → ℂ) i • (1 : M)‖ ≤ U := by simpa using hB
  have hOne (b : J → ℂ) (hbD : ∀ i, ‖D - b i • (1 : M)‖ ≤ U)
      (hbB : ∀ i, ‖B - b i • (1 : M)‖ ≤ U) : ‖η b‖ ≤ 2 * (k + 1 : ℝ) * U ^ 4 + err :=
    (norm_crossoverArcOrdinarySourceLog_le_on_bounded_chart n W hW hn ht hScale _ _
      (hRatio b hbD) (hPin b hbB) hSmall).trans_eq (by unfold err; ring)
  refine ⟨hOne 0 hD₀ hB₀, hOne a hDa hBa, ?_⟩
  have h := norm_crossoverSpatialOrdinarySourceLog_sub_le_inv_width n W hW hn ht hScale D B G S
    (fun i => (R i)⁻¹) (fun i => (ginibreRingAngularLower Y i)⁻¹) Y a hTrace hGUnit hU hD hB hDa hBa hG
    (fun i => (CStarRing.norm_coe_unitary (Y i)).le) hY hδ hSmall
  have hExpansion (b : J → ℂ) : η b = crossoverArcOrdinarySourceLog n W t
      (crossoverSpatialOrdinaryRatioBlock D b R Y)
      (fun i => ((B - b i • (1 : M))ᴴ * G i * (B - b i • (1 : M)) * (S i)⁻¹).trace) := by
    unfold η crossoverSpatialOrdinaryPinLog
    congr 1
    funext i
    simp only [crossoverSpatialPinTrace, ginibreRingAmplitudeBlock_crossGram, G, S]
  have hZero (i : J) : ‖(R i)⁻¹ * D * (ginibreRingAngularLower Y i)⁻¹ * Dᴴ * (Y i).valᴴ‖ ≤ U ^ 4 :=
    norm_crossoverSpatialOrdinaryRatioBlock_le _ _ _ (Y i) hD (hR i) (hY i)
  rw [hExpansion a, hExpansion 0]
  unfold crossoverSpatialOrdinaryRatioBlock
  simpa only [Pi.zero_apply, zero_smul, sub_zero, err] using h hZero (hRatio a hDa)

end NHBandPoisson
