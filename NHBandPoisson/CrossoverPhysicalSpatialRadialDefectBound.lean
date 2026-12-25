module

public import NHBandPoisson.CrossoverPhysicalRadialDefectBound
public import NHBandPoisson.CrossoverPhysicalSpatialSpecialFactor
public import NHBandPoisson.CrossoverSpatialPinEnergy

/-! The spatial special determinant has a radial defect bound with
arbitrarily small exponential growth in the pin energy. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k + 1)
local notation "J[" l "]" => Fin (l + 1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "V[" k "," l "]" => Matrix (J[l] × F[k]) (F[k]) ℂ
local notation "X[" k "," l "]" => GinibreHermitianComponent (k + 1) → RingIncrements (l + 1)

set_option maxHeartbeats 4800000 in
theorem exists_norm_ginibreRingSpatialSpecialRadialFactor_le_with_radialDefects (k : ℕ)
    {δ β τ θ : ℝ} (hδ : 0 < δ) (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hθ : 0 < θ) :
    ∃ b : ℕ, 0 < b ∧ ∃ d K C : ℝ, 0 < d ∧ 0 ≤ K ∧ 0 < C ∧ ∀ {l : ℕ}, 3 ≤ l + 1 → b ≤ l + 1 →
    ∀ (x : X[k,l]), x ∈ ginibreFrameClippingBox β →
    ∀ s : ℂ, δ ≤ 1 - ‖s‖ ^ 2 → ∀ ξ : F[k] → ℂ, (∀ j, ‖ξ j‖ ≤ 1 ∧ ‖ξ j - s‖ ≤ d) →
    ∀ (S : J[l] → M[k]) (Y : J[l] → ComplexUnitary (F[k])) (rₛ : ℝ), 0 ≤ rₛ → rₛ ≤ d →
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    (∀ i, ‖g i - 1‖ ≤ d ∧ ‖h i - 1‖ ≤ d) →
    (∀ i, ‖((Y i)⁻¹ * Y (finRotate (l + 1) i)).val - 1‖ ≤ d) →
    ∀ (z : F[k] → ℂ) (B D : M[k]) (a : J[l] → ℂ) (ε : ℝ),
    Matrix.diagonal z = s • (1 : M[k]) + (ε : ℂ) • D →
    ∀ (U : Matrix (J[l] × F[k]) (Fin ((k + 1) * l)) ℂ), Uᴴ * U = 1 →
    let V : V[k,l] := ginibreRingFrameNormalScale l •
      ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    U * Uᴴ + V * Vᴴ = 1 →
    let R (i : J[l]) := S i - ginibreRingRadialShift ξ Y i
    let R' (i : J[l]) := crossoverWishartRadiusClip rₛ S i - ginibreRingRadialShift ξ Y i
    let Δ := (ginibreTangentFourierDeterminant l (‖s‖ ^ 2) : ℂ) ^ Fintype.card (F[k] × F[k])
    let G' := ginibreRingGaugedAugmented g h R' Y s
    let G₀ := ginibreRingGaugedAugmentedFlat l (k + 1) s
    let j := ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ
    let b₀ := (2 + 4 * C * (k + 1 : ℝ) ^ 4) * (1 + (l + 1 : ℝ)) ^ 2
    let P := ∏ i ∈ crossoverWishartRadiusDefectSites rₛ S, (b₀ * (1 + ‖S i‖)) ^ ((k + 1) * (k + 1))
    let T (i : J[l]) := (ε : ℂ) • (B - a i • 1)
    let X := ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V T
    ∀ (W H γ : ℝ), 0 < W → W * (l + 1 : ℝ) * ε ^ 2 = 1 → 0 ≤ H →
    (l + 1 : ℝ) / W ≤ γ → (∀ i, ginibreHilbertSchmidtSq (D - a i • (1 : M[k])) ≤ H) →
    ‖ginibreRingSpatialSpecialRadialFactor z (fun i => s • (1 : M[k]) + T i) a ε V U R Y / Δ‖ ≤
      ‖(ginibreFramePhysicalJacobian x) ^ (k + 1)‖ * ‖G'.det / G₀.det‖ *
        Real.exp (K * (1 + (j : ℝ)) + θ * (2 * (k + 1 : ℝ) * γ * (H + W * X / 3))) * P := by
  obtain ⟨b, hb, d, K, C, hd, hK, hC, hBound⟩ :=
    exists_norm_det_ginibrePhysicalGradeSite_le_with_radialDefects k hδ hβ hτ hθ
  refine ⟨b, hb, d, K, C, hd, hK, hC, ?_⟩
  intro l hL hbL x hx s hs ξ hξ S Y rₛ hrₛ hrd g h hFields hAngles z B D a ε hDiag U hU V hP
    R R' Δ G' G₀ j b₀ P T X W H γ hW hScale hH hRatio hD
  let M₁ := ginibreRingSpatialResidualBySite V B D a ε
  let T₀ := (1 : M[k]) ⊗ₖ ((ε : ℂ) • D) - ((ε : ℂ) • B) ⊗ₖ (1 : M[k])
  obtain ⟨Q, hQ, hGrade⟩ := hBound hL hbL x hx s hs ξ hξ S Y rₛ hrₛ hrd hFields hAngles M₁ T₀
    (card_ginibreRingSpatialResidualBySite_row_support_le hL V B D a ε)
    (ginibrePhysicalFrame_spatialResidual_and_volterra_in_modes hL x B D a ε).1
  have hSite := det_ginibrePhysicalSpatialGradeSite_one_eq_specialRadialFactor
    hL s z x R Y B D a ε hDiag U hU hP Q hQ
  dsimp only at hSite hGrade
  rw [ginibreRingFlavoredFrameDifference_in_modes (ginibreFramePhysicalPrefix x)] at hSite
  simp only [R, M₁, V] at hSite hGrade
  erw [hSite] at hGrade
  have hCov (i : J[l]) : (flagConstraintCovariance (ginibreRingAmplitudeActive i) V).PosDef :=
    ginibreRingAmplitudeFrame_constraintGram_scaled_posDef hL (ginibreFramePhysicalPrefix x)
      (ginibreFramePhysicalPrefix_isUnit_det x) (ginibreRingFrameNormalScale_ne_zero l) i
  have hEnergy : (l + 1 : ℝ) * ginibreComplexFrobeniusSq M₁ ≤
      2 * (k + 1 : ℝ) * γ * (H + W * X / 3) :=
    ginibreRingSpatialResidual_scale_le V B D a ε W hW hScale hCov hH hRatio hD
  have hExp := Real.exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_left hEnergy hθ.le)
    (K * (1 + (j : ℝ))))
  have hP₀ : 0 ≤ P := Finset.prod_nonneg (fun _ _ => by unfold b₀; positivity)
  exact hGrade.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hExp (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hP₀)

end NHBandPoisson
