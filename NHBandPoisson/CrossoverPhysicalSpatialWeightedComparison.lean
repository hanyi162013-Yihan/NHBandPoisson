module

public import NHBandPoisson.CrossoverPhysicalSpatialCenterComparison
public import NHBandPoisson.CrossoverPhysicalSpatialRegularBorder
public import NHBandPoisson.CrossoverSpatialPhysicalWeight

/-! Quantitative comparison for the exact finite ordinary and special
determinants with the Gaussian pin weight at a microscopic origin chart. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin (k + 1)
local notation "P" => F × F
local notation "M" => Matrix F F ℂ
local notation "X" => GinibreHermitianComponent (k + 1) → RingIncrements (l + 1)

set_option maxHeartbeats 4300000 in
theorem norm_ginibreRingSpatialPinWeightedDeterminant_sub_le_at_zero
    (hL : 3 ≤ l + 1) (n W : ℕ) (hW : 0 < W) (hn : n ≤ W) (x : X) (R : J → M)
    (y : J → ComplexUnitary F) (ξ : F → ℂ) (B : M) (a : J → ℂ)
    (V : Matrix (J × F) (Fin ((k + 1) * l)) ℂ) (hV : Vᴴ * V = 1)
    {U K A C δ : ℝ} (hU : 1 ≤ U) (ha : ∀ i, ‖a i‖ ≤ K) (hA : (l + 1 : ℝ) / W ≤ A)
    (hR : ∀ i, IsUnit (R i).det) (hy : ∀ i, IsUnit (ginibreRingAngularLower y i).det)
    (hRi : ∀ i, ‖(R i)⁻¹‖ ≤ U) (hyi : ∀ i, ‖(ginibreRingAngularLower y i)⁻¹‖ ≤ U) :
    let D := Matrix.diagonal ξ
    B.trace = D.trace → ‖D‖ ≤ U → ‖B‖ ≤ U →
    (∀ i, ‖D - a i • (1 : M)‖ ≤ U) → (∀ i, ‖B - a i • (1 : M)‖ ≤ U) →
    let Q₀ := ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    let Q := ginibreRingFrameNormalScale l • Q₀
    V * Vᴴ + Q * Qᴴ = 1 →
    let G := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) R y 0
    let G₀ := ginibreRingGaugedAugmentedFlat l (k + 1) 0
    IsUnit G.det → ‖G⁻¹‖ ≤ C →
    let F₀ (i : J) := (ginibreRingBlockRows Q₀ i)ᴴ * ginibreRingBlockRows Q₀ i
    let S (i : J) := flagConstraintCovariance (ginibreRingAmplitudeActive i) Q₀
    let L (i : J) := ginibreRingBlockRows Q₀ i ⊗ₖ (1 : M)
    (∀ i, IsUnit (F₀ i).det) → (∀ i, IsUnit (S i).det) →
    (∀ i, ‖F₀ i‖ ≤ U) → (∀ i, ‖(S i)⁻¹‖ ≤ U) →
    (∀ i, ‖L i‖ ≤ U) → (∀ i, ‖(L i)⁻¹‖ ≤ U) →
    (∀ i, ‖(R i)⁻¹ - 1‖ + ‖(ginibreRingAngularLower y i)⁻¹ - (y i).val‖ +
      ‖(S i)⁻¹ - (F₀ i)⁻¹‖ ≤ δ) →
    let ε := (Real.sqrt ((l + 1 : ℝ) * W))⁻¹
    ε ^ 2 * U ^ 4 ≤ 1 / 2 →
    let r := (2 * (k + 1 : ℝ) * (U ^ 4) ^ 2 + ((W : ℝ) - (n : ℝ)) * (k + 1 : ℝ) * U ^ 4) / W
    let M₀ := 2 * (k + 1 : ℝ) * U ^ 4 + r
    let E := 2 * r + 2 * (k + 1 : ℝ) * U ^ 3 * δ
    E ≤ 1 →
    let H := (Fintype.card (P ⊕ P) : ℝ) +
      (1 + C ^ 2) * (2 * ((Fintype.card P : ℝ) * U) ^ 2) * (Fintype.card P : ℝ) +
      2 * C ^ 2 * (A * ((k + 1 : ℝ) ^ 6 * U ^ 2 * (U + U ^ 3)) ^ 2)
    let w₀ := ∏ i : J, ((ginibreRingRadialAngularFactor y i).det * (R i).det) ^ n
    let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ) ^ Fintype.card P
    let z (j : F) := (ε : ℂ) * ξ j
    let T (b : J → ℂ) (i : J) := (ε : ℂ) • (B - b i • (1 : M))
    let f (b : J → ℂ) :=
      ((∏ i : J, (ginibreRingOrdinaryRedistributedFactor (fun j => (ε : ℂ) * (ξ j - b i)) R y i) ^ n) *
        (Real.exp (-(W : ℝ) * ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q (T b)) : ℂ)) *
        (ginibreRingSpatialSpecialRadialFactor z (T b) b ε Q V R y / Δ)
    ‖f a - f 0‖ ≤ ‖w₀‖ * (‖(2 / 3 : ℂ) ^ Fintype.card P * (G.det / G₀.det)‖ * Real.exp M₀ *
      (Real.exp (4 * H + 1) *
        Real.sqrt (C ^ 2 * (2 * (4 * (k + 1 : ℝ) ^ 4 * (U ^ 2 * K * (1 + U ^ 2)) ^ 2 / W))) +
        2 * Real.exp (H / 2) * E)) := by
  intro D hTr hD hB hDa hBa Q₀ Q hProj G G₀ hG hC F₀ S L hF₀ hS₀ hF hS hL₀ hLi hDev ε hSmall r M₀ E hE
    H w₀ Δ z T f
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hε : 0 ≤ ε ^ 2 := sq_nonneg _
  let η (b : J → ℂ) := crossoverSpatialOrdinaryPinLog n W (ε ^ 2) B D b Q₀ R y
  obtain ⟨hη₀, hη₁, hη⟩ := crossoverSpatialOrdinaryPinLog_bounds_on_regular_chart
    n W hW hn B D a Q₀ R y hU hTr hB hD hBa hDa hRi hyi hF₀ hF hS hDev hSmall
  have hMean (i : J) : (∑ j, ginibreRingOrdinaryWeight i j • F₀ j : M) = S i :=
    (ginibreRingAmplitudeActive_gram_eq_weighted_blockRows Q₀ i).symm
  have hMeanUnit (i : J) : IsUnit (∑ j, ginibreRingOrdinaryWeight i j • F₀ j : M).det := by
    rw [hMean]; exact hS₀ i
  have hMeanInv (i : J) : ‖(∑ j, ginibreRingOrdinaryWeight i j • F₀ j : M)⁻¹‖ ≤ U := by
    rw [hMean]; exact hS i
  have hD₀ (i : J) : ‖D - (0 : J → ℂ) i • (1 : M)‖ ≤ U := by simpa using hD
  have hB₀ (i : J) : ‖B - (0 : J → ℂ) i • (1 : M)‖ ≤ U := by simpa using hB
  have hBorder (b : J → ℂ) (hbD : ∀ i, ‖D - b i • (1 : M)‖ ≤ U) (hbB : ∀ i, ‖B - b i • (1 : M)‖ ≤ U) :=
    ginibreComplexFrobeniusSq_crossoverPhysicalSpatialBorder_le_on_regular_chart x y G B D b hWr
      (zero_le_one.trans hU) hA hC hbD hbB hF hMeanUnit hMeanInv hL₀ hLi
  have hz : Matrix.diagonal z = (ε : ℂ) • D := by
    change Matrix.diagonal ((ε : ℂ) • ξ) = _
    rw [Matrix.diagonal_smul]
  let special (b : J → ℂ) := ginibreRingSpatialSpecialRadialFactor z (T b) b ε Q V R y / Δ
  have hPoint (b : J → ℂ) (hbD : ∀ i, ‖D - b i • (1 : M)‖ ≤ U) :
      f b = w₀ * (Complex.exp (η b) * special b) := by
    have hSmall' (i : J) : ‖((ε ^ 2 : ℝ) : ℂ) • crossoverSpatialOrdinaryRatioBlock D b R y i‖ ≤ 1 / 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε]
      exact (mul_le_mul_of_nonneg_left (norm_crossoverSpatialOrdinaryRatioBlock_le _ _ _ (y i)
        (hbD i) (hRi i) (hyi i)) hε).trans hSmall
    have hExact := exp_crossoverSpatialOrdinaryPinLog_mul_reference n W ξ B D b ε rfl Q₀ R y hR hy hSmall'
    have hPin := ginibreSpatialMeanCost_smul_frame ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q₀ (T b)
      (ginibreRingFrameNormalScale_ne_zero l) hS₀
    unfold f
    rw [hPin, ← hExact]
    change (Complex.exp (η b) * w₀) * special b = w₀ * (Complex.exp (η b) * special b)
    ac_rfl
  have hComp := norm_exp_mul_ginibreRingSpatialSpecialRadialFactor_normalized_sub_le_at_zero hL x R y z B D a
    (η 0) (η a) V hV hWr (zero_le_one.trans hU) ha
    ((Complex.re_le_norm _).trans hη₀) ((Complex.re_le_norm _).trans hη₁) hE hη
    hProj hG hz hF hMeanUnit hMeanInv hL₀ hLi (hBorder 0 hD₀ hB₀) (hBorder a hDa hBa)
  rw [hPoint a hDa, hPoint 0 hD₀, ← mul_sub, norm_mul]
  refine mul_le_mul_of_nonneg_left (hComp.trans ?_) (norm_nonneg _)
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hC 2
  have hNonneg : 0 ≤ 2 * (4 * (k + 1 : ℝ) ^ 4 * (U ^ 2 * K * (1 + U ^ 2)) ^ 2 / W) := by positivity
  exact mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hSq hNonneg)) (Real.exp_nonneg (4 * H + 1)))
    (2 * Real.exp (H / 2) * E))
    (by positivity)

end NHBandPoisson
