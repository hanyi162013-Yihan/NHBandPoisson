module

public import NHBandPoisson.CrossoverPhysicalSpatialDefectCompression
public import NHBandPoisson.CrossoverPhysicalPositiveDefectRowReserve
public import NHBandPoisson.CrossoverPositiveDefectRowProduct

/-! The exact spatial determinant uses the scaled Volterra comparison
with unrestricted positive increments at the failed sites. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k + 1)
local notation "J[" l "]" => Fin (l + 1)
local notation "P[" k "]" => F[k] × F[k]
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "I[" k "," l "]" => (J[l] × P[k]) ⊕ (J[l] × P[k])
local notation "N[" k "," l "]" => Matrix (I[k,l]) (I[k,l]) ℂ
local notation "X[" k "," l "]" => GinibreHermitianComponent (k + 1) → RingIncrements (l + 1)

set_option maxHeartbeats 5100000 in
theorem exists_norm_ginibreRingSpatialSpecialRadialFactor_le_with_positive_defects (k : ℕ)
    {δ β τ C θ : ℝ} (hδ : 0 < δ) (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hC : 0 < C) (hθ : 0 < θ) :
    ∃ b : ℕ, 0 < b ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ {l : ℕ}, 3 ≤ l + 1 → b ≤ l + 1 →
    ∀ (x : X[k,l]) (T : Finset J[l]),
    (∀ i ∉ T, ∀ j, |ginibreHermitianTangentComponent (ginibreFrameClosedTangentField x i) j| ≤ β) →
    ∀ s : ℂ, δ ≤ 1 - ‖s‖ ^ 2 → ∀ (z : F[k] → ℂ) (R : J[l] → M[k]) (Y : J[l] → ComplexUnitary (F[k]))
      (B D : M[k]) (a : J[l] → ℂ) (ε : ℝ),
    Matrix.diagonal z = s • (1 : M[k]) + (ε : ℂ) • D →
    ∀ (U : Matrix (J[l] × F[k]) (Fin ((k + 1) * l)) ℂ), Uᴴ * U = 1 →
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    U * Uᴴ + V * Vᴴ = 1 →
    ∀ (A : N[k,l]) (S : Finset (I[k,l])), IsUnit A.det →
    (∀ i, ∑ j, ‖A⁻¹ i j‖ ≤ C) → (∀ j, ∑ i, ‖A⁻¹ i j‖ ≤ C) →
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    let P := ginibreRingUngaugedAugmented g h R Y s - A
    (∀ i ∉ S, ∀ j, P i j = 0) →
    let G₀ := ginibreRingGaugedAugmentedFlat l (k + 1) s
    let Δ := (ginibreTangentFourierDeterminant l (‖s‖ ^ 2) : ℂ) ^ Fintype.card (P[k])
    let g₀ := crossoverPositiveClippedTransfer (ginibreFrameClosedTangentField x) T
    let j := ginibreGreedyIntervalCount (ginibreFrameIntervalTransferLog g₀) τ
    let c := ∑ i ∈ T, (1+crossoverPositiveDefectSiteCost (ginibreFrameClosedTangentField x i)/
      schurScalarCoercivityConstant)
    let M₁ := ginibreRingSpatialResidualBySite V B D a ε
    ‖ginibreRingSpatialSpecialRadialFactor z (fun i => s • (1 : M[k]) + (ε : ℂ) • (B - a i • 1)) a ε V U R Y / Δ‖ ≤
      ‖(ginibreFramePhysicalJacobian x) ^ (k + 1)‖ * ‖A.det / G₀.det‖ *
        Real.exp (K * (1 + (j : ℝ) + T.card) + θ * ((l + 1 : ℝ) * ginibreComplexFrobeniusSq M₁)+(k+1:ℝ)^2*c) *
        (2 ^ S.card * ∏ i ∈ S, (1 + (crossoverDefectRowRadius C S P i)⁻¹)) := by
  obtain ⟨b, hb, K, hK, hCircle⟩ := exists_norm_det_ginibreSparseRingResidual_positive_defectRows_le k hβ hτ hC hθ
    (Fintype.card (P[k] ⊕ P[k]))
  refine ⟨b, hb, K, hK, ?_⟩
  intro l hL hl x T hx s hs z R Y B D a ε hz U hU V hV A S hA hRows hCols g h P hP G₀ Δ g₀ j c M₁
  let H := ginibreFrameTensorPhysicalPrefix x
  let Q₀ := ginibreCycleFrameAdjoint l H
  let v : Matrix ((P[k] × Fin l) ⊕ P[k]) (P[k]) ℂ := ginibreCycleNormalColumns l
  let f (i : J[l]) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
  let E := ginibreResidualOffDiagonal (M₁ * ginibreCutVolterraMatrix (ginibreTensorTransferPrefix f))
  let G := ginibreRingUngaugedAugmented g h R Y s
  let e := ginibreCycleModeToRingIndex l (P[k])
  let ep := (ginibrePairedComplementOrder (P[k] × Fin l) (P[k])).trans (Equiv.sumCongr e e)
  let T₀ := (1 : M[k]) ⊗ₖ ((ε : ℂ) • D) - ((ε : ℂ) • B) ⊗ₖ (1 : M[k])
  obtain ⟨Q, Z, W, hQ, hZ⟩ := exists_ginibreCyclePairedNormalFrames l H
    (ginibreFrameTensorPhysicalPrefix_isUnit x) (ginibreFrameTensorPhysicalPrefix_mass x)
  have hNormal : (M₁.submatrix e e) * (Q₀ * v) = (Q₀ * v) * T₀ :=
    (ginibrePhysicalFrame_spatialResidual_and_volterra_in_modes hL x B D a ε).1
  obtain ⟨C₀, hEq⟩ := exists_ginibrePhysicalSource_edge_minor hL x R Y s M₁ T₀ Q Z W hQ hZ hNormal
  have hSparse := card_ginibreRingSpatialResidualBySite_row_support_le hL V B D a ε
  have hDet := hCircle rfl hl x M₁ A P S C₀ ep T hSparse hx hA hRows hCols hP 1
  have hSum : A + P = G := by unfold P G; abel
  rw [hSum, one_smul, norm_one, one_pow, mul_one] at hDet
  let d₀ := ((C₀.valᴴ * (G + E) * C₀.val).submatrix (ep ∘ Sum.inr) (ep ∘ Sum.inr)).det
  let J₀ := ‖(Zᴴ * (Q₀ * ginibreFlavoredCycleDifference l * Q₀⁻¹) * Q).det‖ ^ 2
  let L := Real.exp (K * (1 + (j : ℝ) + T.card) + θ * ((l + 1 : ℝ) * ginibreComplexFrobeniusSq M₁)+(k+1:ℝ)^2*c)
  let H₀ := 2 ^ S.card * ∏ i ∈ S, (1 + (crossoverDefectRowRadius C S P i)⁻¹)
  have hBound : ‖d₀‖ ≤ ‖A.det‖ * L * H₀ := hDet.trans_eq (by unfold L H₀; ring)
  have hSpecial := det_ginibrePhysicalSpatialGradeSite_one_eq_specialRadialFactor hL s z x R Y B D a ε hz U hU hV Q hQ
  dsimp only at hSpecial
  rw [ginibreRingFlavoredFrameDifference_in_modes (ginibreFramePhysicalPrefix x)] at hSpecial
  have hExact := hEq 1
  simp only [one_smul] at hExact
  change _ = (J₀ : ℝ) • d₀ at hExact
  have hRead : ginibreRingSpatialSpecialRadialFactor z
      (fun i => s • (1 : M[k]) + (ε : ℂ) • (B - a i • 1)) a ε V U R Y = (J₀ : ℝ) • d₀ :=
    hSpecial.symm.trans hExact
  rw [hRead, norm_div, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  have hJac : J₀ / ‖Δ‖ ≤ ‖(ginibreFramePhysicalJacobian x) ^ (k + 1)‖ / ‖G₀.det‖ :=
    ginibrePhysicalCompressionJacobian_normalized_le hδ s hs x Q Z W hQ hZ
  calc
    J₀ * ‖d₀‖ / ‖Δ‖ = (J₀ / ‖Δ‖) * ‖d₀‖ := by ring
    _ ≤ (‖(ginibreFramePhysicalJacobian x) ^ (k + 1)‖ / ‖G₀.det‖) * (‖A.det‖ * L * H₀) :=
      mul_le_mul hJac hBound (norm_nonneg _) (by positivity)
    _ = _ := by rw [norm_div]; change _ = _ * _ * L * H₀; ring

set_option maxHeartbeats 3500000 in
theorem exists_norm_ginibreRingSpatialSpecialRadialFactor_le_with_positive_clipped_rows_fixed_radius (k : ℕ)
    {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 ≤ β) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ {τ θ : ℝ}, 0 ≤ τ → 0 < θ →
      ∃ b : ℕ, 0 < b ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ {l : ℕ}, 3 ≤ l + 1 → b ≤ l + 1 →
    ∀ (x : X[k,l]) (T : Finset J[l]),
    (∀ i ∉ T, ∀ j, |ginibreHermitianTangentComponent (ginibreFrameClosedTangentField x i) j| ≤ β) →
    ∀ s : ℂ, δ ≤ 1 - ‖s‖ ^ 2 → ∀ (z : F[k] → ℂ) (R : J[l] → M[k]) (Y : J[l] → ComplexUnitary (F[k]))
      (A : J[l] → ℂ) (B D : M[k]) (ε : ℝ) (S : Finset (J[l])),
    Matrix.diagonal z = s • (1 : M[k]) + (ε : ℂ) • D →
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    (∀ i ∉ S, ∀ j, cyclicBlockDistance i j ≤ 1 → ‖g j - 1‖ ≤ d ∧ ‖h j - 1‖ ≤ d) →
    (∀ i ∉ S, ‖R i - ((1 - ‖s‖ ^ 2 : ℝ) : ℂ) • 1‖ ≤ d) →
    (∀ i ∉ S, ∀ j, cyclicBlockDistance i j ≤ 1 → ‖(Y i).val - (Y j).val‖ ≤ d / 2) →
    ∀ (U : Matrix (J[l] × F[k]) (Fin ((k + 1) * l)) ℂ), Uᴴ * U = 1 →
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    U * Uᴴ + V * Vᴴ = 1 →
    let G := ginibreRingGaugedAugmented g h R Y s
    let G₀ := ginibreRingGaugedAugmentedFlat l (k + 1) s
    let G' := crossoverAugmentedReplaceRows G G₀ S
    let _E := ginibreRingUngaugedAugmented g h R Y s - crossoverRingUngaugeAugmented Y G'
    let _rows := (Finset.univ : Finset (I[k,l])).filter (fun i => ginibreRingAugmentedSite i ∈ S)
    let Δ := (ginibreTangentFourierDeterminant l (‖s‖ ^ 2) : ℂ) ^ Fintype.card (P[k])
    let g₀ := crossoverPositiveClippedTransfer (ginibreFrameClosedTangentField x) T
    let j := ginibreGreedyIntervalCount (ginibreFrameIntervalTransferLog g₀) τ
    let c := ∑ i ∈ T, (1+crossoverPositiveDefectSiteCost (ginibreFrameClosedTangentField x i)/
      schurScalarCoercivityConstant)
    let B₀ (i : J[l]) := (1+‖g i‖+‖h i‖)^4
    let p := Fintype.card (P[k] ⊕ P[k])
    let L := 7*(k+1:ℝ)^2*(3*(p:ℝ))
    let H := 2+4*C*(l+1:ℝ)*(p:ℝ)*(1+L)
    let M₁ := ginibreRingSpatialResidualBySite V B D A ε
    ‖ginibreRingSpatialSpecialRadialFactor z (fun i => s • (1 : M[k]) + (ε : ℂ) • (B - A i • 1)) A ε V U R Y / Δ‖ ≤
      ‖(ginibreFramePhysicalJacobian x) ^ (k + 1)‖ * ‖G'.det / G₀.det‖ *
        Real.exp (K * (1 + (j : ℝ) + T.card) + θ * ((l + 1 : ℝ) * ginibreComplexFrobeniusSq M₁)+(k+1:ℝ)^2*c) *
        (∏ i ∈ S, (H*(B₀ i*B₀ (finRotate (l+1) i)*(1+‖R i‖)))^p) := by
  obtain ⟨d, C, hd, hC, hInv⟩ := exists_crossoverAugmentedReplaceRows_ungauged_inverse_sums_of_local_frame k hδ
  refine ⟨d,C,hd,hC,?_⟩
  intro τ θ hτ hθ
  obtain ⟨b, hb, K, hK, hBound⟩ := exists_norm_ginibreRingSpatialSpecialRadialFactor_le_with_positive_defects
    k hδ hβ hτ hC hθ
  refine ⟨b,hb,K,hK,?_⟩
  intro l hL hl x T hx s hs z R Y A B D ε S hz g h hLoc hR hY U hU V hV G G₀ G' E rows Δ g₀ j c B₀ p L H M₁
  obtain ⟨hG, hDet, hRow, hCol⟩ := hInv s hs g h R Y S hLoc hR hY
  have hSupport (i : I[k,l]) (hi : i ∉ rows) (j : I[k,l]) : E i j = 0 := by
    have hi' : ginibreRingAugmentedSite i ∉ S := by simpa [rows] using hi
    have h := crossoverRingUngaugeAugmented_replaceRows_row_support Y G G₀ S i hi' j
    simpa only [E, G, G₀, G', crossoverRingUngaugeAugmented_eq] using h
  have hSpec := hBound hL hl x T hx s hs z R Y B D A ε hz U hU hV
    (crossoverRingUngaugeAugmented Y G') rows hG hRow hCol hSupport
  dsimp only at hSpec
  have hRatio : ‖(crossoverRingUngaugeAugmented Y G').det /
      (ginibreRingGaugedAugmentedFlat l (k + 1) s).det‖ = ‖G'.det / G₀.det‖ := by
    rw [norm_div, norm_div, hDet]
  rw [hRatio] at hSpec
  have hCost := crossoverPhysicalDefectRowProduct_le_local_frame_polynomial g h R Y S hδ hs hC
  have hE : ginibreRingUngaugedAugmented g h R Y s - crossoverRingUngaugeAugmented Y G' =
      crossoverRingUngaugeAugmented Y (G-G') := by
    rw [← crossoverRingUngaugeAugmented_eq]
    simp only [G,crossoverRingUngaugeAugmented,Matrix.mul_sub,Matrix.sub_mul]
  rw [hE] at hSpec
  exact hSpec.trans (mul_le_mul_of_nonneg_left hCost (by positivity))

set_option maxHeartbeats 3500000 in
theorem exists_norm_ginibreRingSpatialSpecialRadialFactor_le_with_positive_clipped_rows (k : ℕ)
    {δ β τ θ : ℝ} (hδ : 0 < δ) (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hθ : 0 < θ) :
    ∃ b : ℕ, 0 < b ∧ ∃ d C K : ℝ, 0 < d ∧ 0 < C ∧ 0 ≤ K ∧ ∀ {l : ℕ}, 3 ≤ l + 1 → b ≤ l + 1 →
    ∀ (x : X[k,l]) (T : Finset J[l]),
    (∀ i ∉ T, ∀ j, |ginibreHermitianTangentComponent (ginibreFrameClosedTangentField x i) j| ≤ β) →
    ∀ s : ℂ, δ ≤ 1 - ‖s‖ ^ 2 → ∀ (z : F[k] → ℂ) (R : J[l] → M[k]) (Y : J[l] → ComplexUnitary (F[k]))
      (A : J[l] → ℂ) (B D : M[k]) (ε : ℝ) (S : Finset (J[l])),
    Matrix.diagonal z = s • (1 : M[k]) + (ε : ℂ) • D →
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    (∀ i ∉ S, ∀ j, cyclicBlockDistance i j ≤ 1 → ‖g j - 1‖ ≤ d ∧ ‖h j - 1‖ ≤ d) →
    (∀ i ∉ S, ‖R i - ((1 - ‖s‖ ^ 2 : ℝ) : ℂ) • 1‖ ≤ d) →
    (∀ i ∉ S, ∀ j, cyclicBlockDistance i j ≤ 1 → ‖(Y i).val - (Y j).val‖ ≤ d / 2) →
    ∀ (U : Matrix (J[l] × F[k]) (Fin ((k + 1) * l)) ℂ), Uᴴ * U = 1 →
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    U * Uᴴ + V * Vᴴ = 1 →
    let G := ginibreRingGaugedAugmented g h R Y s
    let G₀ := ginibreRingGaugedAugmentedFlat l (k + 1) s
    let G' := crossoverAugmentedReplaceRows G G₀ S
    let _E := ginibreRingUngaugedAugmented g h R Y s - crossoverRingUngaugeAugmented Y G'
    let _rows := (Finset.univ : Finset (I[k,l])).filter (fun i => ginibreRingAugmentedSite i ∈ S)
    let Δ := (ginibreTangentFourierDeterminant l (‖s‖ ^ 2) : ℂ) ^ Fintype.card (P[k])
    let g₀ := crossoverPositiveClippedTransfer (ginibreFrameClosedTangentField x) T
    let j := ginibreGreedyIntervalCount (ginibreFrameIntervalTransferLog g₀) τ
    let c := ∑ i ∈ T, (1+crossoverPositiveDefectSiteCost (ginibreFrameClosedTangentField x i)/
      schurScalarCoercivityConstant)
    let B₀ (i : J[l]) := (1+‖g i‖+‖h i‖)^4
    let p := Fintype.card (P[k] ⊕ P[k])
    let L := 7*(k+1:ℝ)^2*(3*(p:ℝ))
    let H := 2+4*C*(l+1:ℝ)*(p:ℝ)*(1+L)
    let M₁ := ginibreRingSpatialResidualBySite V B D A ε
    ‖ginibreRingSpatialSpecialRadialFactor z (fun i => s • (1 : M[k]) + (ε : ℂ) • (B - A i • 1)) A ε V U R Y / Δ‖ ≤
      ‖(ginibreFramePhysicalJacobian x) ^ (k + 1)‖ * ‖G'.det / G₀.det‖ *
        Real.exp (K * (1 + (j : ℝ) + T.card) + θ * ((l + 1 : ℝ) * ginibreComplexFrobeniusSq M₁)+(k+1:ℝ)^2*c) *
        (∏ i ∈ S, (H*(B₀ i*B₀ (finRotate (l+1) i)*(1+‖R i‖)))^p) := by
  obtain ⟨d,C,hd,hC,H⟩ := exists_norm_ginibreRingSpatialSpecialRadialFactor_le_with_positive_clipped_rows_fixed_radius k hδ hβ
  obtain ⟨b,hb,K,hK,h⟩ := H hτ hθ
  exact ⟨b,hb,d,C,K,hd,hC,hK,h⟩

end NHBandPoisson
