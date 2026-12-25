module

public import NHBandPoisson.CrossoverPhysicalRegularBorderBound
public import NHBandPoisson.CrossoverSpatialRegularResidual

/-! The centered normalized border has a uniform Hilbert–Schmidt
bound in terms of the unnormalized site height chart and aspect ratio. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin (k + 1)
local notation "P" => F × F
local notation "I" => J × P
local notation "M" => Matrix F F ℂ
local notation "X" => GinibreHermitianComponent (k + 1) → RingIncrements (l + 1)

private theorem norm_cycleFrameAdjoint_le_of_site_bounds (H : J → Matrix P P ℂ)
    {U : ℝ} (hU : 0 ≤ U) (hH : ∀ i, ‖H i‖ ≤ U) (hHi : ∀ i, ‖(H i)⁻¹‖ ≤ U)
    (hUnit : ∀ i, IsUnit (H i).det) :
    ‖ginibreCycleFrameAdjoint l H‖ ≤ (Fintype.card P : ℝ) * U ∧
      ‖(ginibreCycleFrameAdjoint l H)⁻¹‖ ≤ (Fintype.card P : ℝ) * U := by
  have hBI : (Matrix.blockDiagonal H)⁻¹ = Matrix.blockDiagonal (fun i => (H i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.blockDiagonal_mul]
    simp only [Matrix.mul_nonsing_inv _ (hUnit _)]
    exact Matrix.blockDiagonal_one
  constructor
  · unfold ginibreCycleFrameAdjoint
    rw [ginibreL2OperatorNorm_submatrix_equiv, Matrix.l2_opNorm_conjTranspose]
    exact l2_norm_ginibreCycleBlockDiagonal_le l H hU hH
  · unfold ginibreCycleFrameAdjoint
    rw [Matrix.inv_submatrix_equiv, ginibreL2OperatorNorm_submatrix_equiv,
      ← Matrix.conjTranspose_nonsing_inv, Matrix.l2_opNorm_conjTranspose, hBI]
    exact l2_norm_ginibreCycleBlockDiagonal_le l (fun i => (H i)⁻¹) hU hHi

set_option maxHeartbeats 2000000 in
theorem ginibreComplexFrobeniusSq_crossoverPhysicalSpatialBorder_le_on_regular_chart
    (x : X) (u : J → ComplexUnitary F) (G : Matrix (I ⊕ I) (I ⊕ I) ℂ) (B D : M) (a : J → ℂ)
    {W U A C : ℝ} (hW : 0 < W) (hU : 0 ≤ U) (hA : (l + 1 : ℝ) / W ≤ A) (hC : ‖G⁻¹‖ ≤ C)
    (hD : ∀ i, ‖D - a i • (1 : M)‖ ≤ U) (hB : ∀ i, ‖B - a i • (1 : M)‖ ≤ U) :
    let Q₀ := ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    let Q := ginibreRingFrameNormalScale l • Q₀
    let F₀ (i : J) := (ginibreRingBlockRows Q₀ i)ᴴ * ginibreRingBlockRows Q₀ i
    let L (i : J) := ginibreRingBlockRows Q₀ i ⊗ₖ (1 : M)
    (∀ i, ‖F₀ i‖ ≤ U) →
    (∀ i, IsUnit (∑ j, ginibreRingOrdinaryWeight i j • F₀ j : M).det) →
    (∀ i, ‖(∑ j, ginibreRingOrdinaryWeight i j • F₀ j : M)⁻¹‖ ≤ U) →
    (∀ i, ‖L i‖ ≤ U) → (∀ i, ‖(L i)⁻¹‖ ≤ U) →
    let ε := (Real.sqrt ((l + 1 : ℝ) * W))⁻¹
    let Z := ginibreRingSpatialResidualBySite Q B D a ε * ginibreRingCutAmplitudeTransfer Q
    ginibreComplexFrobeniusSq (crossoverPhysicalGaugedBorderNormalized x u G Z) ≤
      (Fintype.card (P ⊕ P) : ℝ) +
        (1 + C ^ 2) * (2 * ((Fintype.card P : ℝ) * U) ^ 2) * (Fintype.card P : ℝ) +
        2 * C ^ 2 * (A * ((k + 1 : ℝ) ^ 6 * U ^ 2 * (U + U ^ 3)) ^ 2) := by
  intro Q₀ Q F₀ L hF hS hSi hL hLi ε Z
  let H := ginibreFrameTensorPhysicalPrefix x
  let S := ginibreCycleFrameAdjoint l H
  have hHd (i : J) : (H i)ᴴ = L i := by
    simp only [H, L, Q₀, ginibreFrameTensorPhysicalPrefix, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ginibreRingBlockRows_amplitudeFrame]
  have hH (i : J) : ‖H i‖ ≤ U := by
    simpa only [← hHd i, Matrix.l2_opNorm_conjTranspose] using hL i
  have hHi (i : J) : ‖(H i)⁻¹‖ ≤ U := by
    simpa only [← hHd i, ← Matrix.conjTranspose_nonsing_inv, Matrix.l2_opNorm_conjTranspose] using hLi i
  obtain ⟨hS₀, hS₁⟩ := norm_cycleFrameAdjoint_le_of_site_bounds H hU hH hHi
    (ginibreFrameTensorPhysicalPrefix_isUnit x)
  have hZ : ginibreComplexFrobeniusSq Z ≤ A * ((k + 1 : ℝ) ^ 6 * U ^ 2 * (U + U ^ 3)) ^ 2 :=
    (ginibreComplexFrobeniusSq_ginibreRingSpatialLiftedResidual_le_of_heightFrame x B D a hW hU hD hB
      hF hS hSi hL hLi).trans (mul_le_mul_of_nonneg_right hA (sq_nonneg _))
  refine (ginibreComplexFrobeniusSq_crossoverPhysicalGaugedBorderNormalized_le x u G Z).trans ?_
  change _ + (1 + ‖G⁻¹‖ ^ 2) * (‖S‖ ^ 2 + ‖S⁻¹‖ ^ 2) * _ +
    2 * ‖G⁻¹‖ ^ 2 * ginibreComplexFrobeniusSq Z ≤ _
  have hC₂ := pow_le_pow_left₀ (norm_nonneg _) hC 2
  have hS₂ : ‖S‖ ^ 2 + ‖S⁻¹‖ ^ 2 ≤ 2 * ((Fintype.card P : ℝ) * U) ^ 2 :=
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hS₀ 2) (pow_le_pow_left₀ (norm_nonneg _) hS₁ 2)).trans_eq
      (by ring)
  exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (add_le_add_right hC₂ 1) hS₂ (by positivity) (by positivity))
      (by positivity : 0 ≤ (Fintype.card P : ℝ))) (Fintype.card (P ⊕ P) : ℝ))
    (mul_le_mul (mul_le_mul_of_nonneg_left hC₂ (by positivity)) hZ
      (ginibreComplexFrobeniusSq_nonneg _) (by positivity))

end NHBandPoisson
