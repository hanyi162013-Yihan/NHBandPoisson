module

public import NHBandPoisson.CrossoverPhysicalSpatialRawBorder
public import NHBandPoisson.CrossoverPhysicalCenterBorderComparison
public import NHBandPoisson.CrossoverPhysicalSpatialScaleInvariance

/-! At the origin the lifted source estimate controls the actual special
determinants on a common physical chart. The two scalar weights can
include the ordinary-coordinate determinants and Gaussian pin weights. -/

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

set_option maxHeartbeats 5000000 in
theorem norm_exp_mul_ginibreRingSpatialSpecialRadialFactor_normalized_sub_le_at_zero
    (hL : 3 ≤ l + 1) (x : X) (R : J → M) (y : J → ComplexUnitary F)
    (z : F → ℂ) (B D : M) (a : J → ℂ) (η₀ η₁ : ℂ)
    (V : Matrix (J × F) (Fin ((k + 1) * l)) ℂ) (hV : Vᴴ * V = 1)
    {W U K H M₀ E : ℝ} (hW : 0 < W) (hU : 0 ≤ U) (ha : ∀ i, ‖a i‖ ≤ K)
    (hη₀ : η₀.re ≤ M₀) (hη₁ : η₁.re ≤ M₀) (hE : E ≤ 1) (hη : ‖η₁ - η₀‖ ≤ E) :
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    V * Vᴴ + Q * Qᴴ = 1 →
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    let G := ginibreRingGaugedAugmented g h R y 0
    let G₀ := ginibreRingGaugedAugmentedFlat l (k + 1) 0
    IsUnit G.det →
    let ε := (Real.sqrt ((l + 1 : ℝ) * W))⁻¹
    Matrix.diagonal z = (ε : ℂ) • D →
    let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ) ^ Fintype.card P
    let Z (b : J → ℂ) := ginibreRingSpatialResidualBySite Q B D b ε * ginibreRingCutAmplitudeTransfer Q
    let A (b : J → ℂ) := crossoverPhysicalGaugedBorderNormalized x y G (Z b)
    let Q₀ := ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    let F₀ (i : J) := (ginibreRingBlockRows Q₀ i)ᴴ * ginibreRingBlockRows Q₀ i
    let L (i : J) := ginibreRingBlockRows Q₀ i ⊗ₖ (1 : M)
    (∀ i, ‖F₀ i‖ ≤ U) →
    (∀ i, IsUnit (∑ j, ginibreRingOrdinaryWeight i j • F₀ j : M).det) →
    (∀ i, ‖(∑ j, ginibreRingOrdinaryWeight i j • F₀ j : M)⁻¹‖ ≤ U) →
    (∀ i, ‖L i‖ ≤ U) → (∀ i, ‖(L i)⁻¹‖ ≤ U) →
    ginibreComplexFrobeniusSq (A 0) ≤ H → ginibreComplexFrobeniusSq (A a) ≤ H →
    let f (b : J → ℂ) := ginibreRingSpatialSpecialRadialFactor z (fun i => (ε : ℂ) • (B - b i • 1)) b ε Q V R y / Δ
    ‖Complex.exp η₁ * f a - Complex.exp η₀ * f 0‖ ≤
      ‖(2 / 3 : ℂ) ^ Fintype.card P * (G.det / G₀.det)‖ * Real.exp M₀ *
        (Real.exp (4 * H + 1) *
          Real.sqrt (‖G⁻¹‖ ^ 2 * (2 * (4 * (k + 1 : ℝ) ^ 4 * (U ^ 2 * K * (1 + U ^ 2)) ^ 2 / W))) +
          2 * Real.exp (H / 2) * E) := by
  intro Q hProj g h G G₀ hG ε hz Δ Z A Q₀ F₀ L hF hS hSi hL₀ hLi hA₀ hA₁ f
  let c := (2 / 3 : ℂ) ^ Fintype.card P * (G.det / G₀.det)
  have hRead (b : J → ℂ) : f b = c * (1 + A b).det := by
    have hBorder := ginibreRingSpatialSpecialRadialFactor_normalized_eq_rawBorder hL 0
      (by simp) z x R y B D b ε (by simpa only [zero_smul, zero_add] using hz) V hV hProj
    let G₁ := ginibreRingUngaugedAugmented g h R y 0
    let d₁ := (crossoverPhysicalRawBorder x (G₁ + ginibreResidualOffDiagonal (Z b))).det
    have h₁ : f b = (2 / 3 : ℂ) ^ Fintype.card P * (d₁ / G₀.det) := by
      simpa only [f, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, Complex.ofReal_one,
        mul_one, zero_smul, zero_add] using hBorder
    have h₂ : d₁ / G.det = (1 + A b).det := by
      unfold d₁ G₁ A
      rw [← crossoverRingUngaugeAugmented_eq]
      exact det_crossoverPhysicalRawBorder_div_eq_gauged x y G (Z b) hG
    rw [h₁, ← h₂]
    unfold c
    simp only [div_eq_mul_inv]
    calc
      _ = (2 / 3 : ℂ) ^ Fintype.card P * d₁ * G₀.det⁻¹ * (G.det * G.det⁻¹) := by
        rw [mul_inv_cancel₀ hG.ne_zero, mul_one]
        ring
      _ = _ := by ring
  have hSize : ginibreComplexFrobeniusSq (Z a - Z 0) ≤
      4 * (k + 1 : ℝ) ^ 4 * (U ^ 2 * K * (1 + U ^ 2)) ^ 2 / W :=
    ginibreComplexFrobeniusSq_ginibreRingSpatialLiftedResidual_sub_le_of_heightFrame x B D a
      hW hU ha hF hS hSi hL₀ hLi
  have hWeighted := norm_exp_mul_det_crossoverPhysicalGaugedBorderNormalized_sub_le_at_zero
    x y g h R (Z 0) (Z a) η₀ η₁ hG hη₀ hη₁ hE hη hA₀ hA₁
  rw [hRead a, hRead 0, mul_left_comm (Complex.exp η₁) c, mul_left_comm (Complex.exp η₀) c, ← mul_sub, norm_mul]
  refine (mul_le_mul_of_nonneg_left hWeighted (norm_nonneg _)).trans ?_
  have hSq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hSize two_pos.le) (sq_nonneg ‖G⁻¹‖))
  have hBound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left hSq (Real.exp_nonneg (4 * H + 1))) (2 * Real.exp (H / 2) * E))
    (Real.exp_nonneg M₀)) (norm_nonneg c)
  exact hBound.trans_eq (mul_assoc ‖c‖ (Real.exp M₀) _).symm

end NHBandPoisson
