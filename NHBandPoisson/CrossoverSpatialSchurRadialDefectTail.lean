module

public import NHBandPoisson.CrossoverPhysicalSpatialRadialDefectBound
public import NHBandPoisson.CrossoverSpatialSchurEnergyTail
public import NHBandPoisson.CrossoverPhysicalSpatialGauge
public import NHBandPoisson.GinibreRingAmplitudeGauge

/-! Triangular-source integration preserves the spatial radial-defect
bound and supplies exponential decay outside the Schur-energy cutoff. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k + 1)
local notation "J[" l "]" => Fin (l + 1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "V[" k "," l "]" => Matrix (J[l] × F[k]) (F[k]) ℂ
local notation "X[" k "," l "]" => GinibreHermitianComponent (k + 1) → RingIncrements (l + 1)
local notation "P[" k "]" => FlagLowerEntry (k + 1)

set_option maxHeartbeats 5600000 in
theorem exists_lintegral_ginibreRingSpatialSchurEnergyTail_le_with_radialDefects (k : ℕ)
    {δ β τ γ : ℝ} (hδ : 0 < δ) (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) :
    ∃ b : ℕ, 0 < b ∧ ∃ d K C : ℝ, 0 < d ∧ 0 ≤ K ∧ 0 < C ∧ ∀ {l : ℕ}, 3 ≤ l + 1 → b ≤ l + 1 →
    ∀ (x : X[k,l]), x ∈ ginibreFrameClippingBox β →
    ∀ {b₁ : ℝ}, 0 < b₁ → (∀ i, ‖ginibreFramePhysicalPrefix x i‖ ≤ b₁) →
    ∀ s : ℂ, δ ≤ 1 - ‖s‖ ^ 2 → ∀ ξ : F[k] → ℂ, (∀ j, ‖ξ j‖ ≤ 1 ∧ ‖ξ j - s‖ ≤ d) →
    ∀ (S : J[l] → M[k]) (Y : J[l] → ComplexUnitary (F[k])) (rₛ : ℝ), 0 ≤ rₛ → rₛ ≤ d →
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    (∀ i, ‖g i - 1‖ ≤ d ∧ ‖h i - 1‖ ≤ d) →
    (∀ i, ‖((Y i)⁻¹ * Y (finRotate (l + 1) i)).val - 1‖ ≤ d) →
    ∀ (z : F[k] → ℂ) (D : M[k]) (a : J[l] → ℂ) (ε W : ℝ),
    0 < W → W * (l + 1 : ℝ) * ε ^ 2 = 1 → (l + 1 : ℝ) / W ≤ γ →
    Matrix.diagonal z = s • (1 : M[k]) + (ε : ℂ) • D →
    ∀ H A₀ : ℝ, 0 ≤ H → (∀ i, ginibreHilbertSchmidtSq (D - a i • (1 : M[k])) ≤ H) →
    (∀ i, ‖a i‖ ≤ A₀) →
    ∀ (Q : V[k,l]) (U : Matrix (J[l] × F[k]) (Fin ((k + 1) * l)) ℂ),
    Uᴴ * U = 1 → U * Uᴴ + Q * Qᴴ = 1 → (∀ i, IsUnit (ginibreRingBlockRows Q i).det) →
    let V : V[k,l] := ginibreRingFrameNormalScale l •
      ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    (∀ i, (ginibreRingBlockRows Q i)ᴴ * ginibreRingBlockRows Q i =
      (ginibreRingBlockRows V i)ᴴ * ginibreRingBlockRows V i) →
    let R (i : J[l]) := S i - ginibreRingRadialShift ξ Y i
    let R' (i : J[l]) := crossoverWishartRadiusClip rₛ S i - ginibreRingRadialShift ξ Y i
    let Δ := (ginibreTangentFourierDeterminant l (‖s‖ ^ 2) : ℂ) ^ Fintype.card (F[k] × F[k])
    let G' := ginibreRingGaugedAugmented g h R' Y s
    let G₀ := ginibreRingGaugedAugmentedFlat l (k + 1) s
    let j := ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ
    let b₀ := (2 + 4 * C * (k + 1 : ℝ) ^ 4) * (1 + (l + 1 : ℝ)) ^ 2
    let P₀ := ∏ i ∈ crossoverWishartRadiusDefectSites rₛ S, (b₀ * (1 + ‖S i‖)) ^ ((k + 1) * (k + 1))
    let T (t : P[k] → ℂ) := schurFlagUpperOfSpectral (fun i => z i - s) t
    let A (t : P[k] → ℂ) (i : J[l]) := T t - ((ε : ℂ) * a i) • (1 : M[k])
    let pin (t : P[k] → ℂ) := W * ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q (A t)
    let f (t : P[k] → ℂ) :=
      ginibreRingSpatialSpecialRadialFactor z (fun i => s • (1 : M[k]) + A t i) a ε Q U R Y / Δ
    ∀ r : ℝ,
      (ENNReal.ofReal (((l + 1 : ℝ) * W) / Real.pi)) ^ Fintype.card (P[k]) *
        (∫⁻ t in {t : P[k] → ℂ | r ≤ W * ginibreRingPhysicalSchurCost x (T t)},
          ENNReal.ofReal (Real.exp (-pin t) * ‖f t‖)) ≤
      ENNReal.ofReal (‖(ginibreFramePhysicalJacobian x) ^ (k + 1)‖ * ‖G'.det / G₀.det‖ * P₀ *
        Real.exp (K * (1 + (j : ℝ)) + H / 8 + (21 / 2) * (k + 1 : ℝ) * A₀ ^ 2 - r / 5) *
        (2 * b₁ ^ 2) ^ Fintype.card (P[k])) := by
  let c := 2 * (k + 1 : ℝ) * γ
  let θ := (8 * (1 + c))⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hden : 0 < 8 * (1 + c) := by positivity
  have hθ : 0 < θ := inv_pos.mpr hden
  have hθc : θ * c ≤ 1 / 8 := by
    unfold θ
    rw [inv_mul_eq_div, div_le_iff₀ hden]
    linarith
  obtain ⟨b, hb, d, K, C, hd, hK, hC, hBound⟩ :=
    exists_norm_ginibreRingSpatialSpecialRadialFactor_le_with_radialDefects k hδ hβ hτ hθ
  refine ⟨b, hb, d, K, C, hd, hK, hC, ?_⟩
  intro l hL hbL x hx b₁ hb₁ hB₁ s hs ξ hξ S Y rₛ hrₛ hrd g h hFields hAngles z D a ε W hW hScale hRatio
    hDiag H A₀ hH hD ha Q U hU hQU hInv V hGram R R' Δ G' G₀ j b₀ P₀ T A pin f r
  obtain ⟨Ω, hΩ, hE, hΛ⟩ := exists_ginibreRingAmplitudeGauge_of_site_grams Q V hInv hGram
  let U₀ := Ω.val * U
  have hU₀ : U₀ᴴ * U₀ = 1 := by
    unfold U₀
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Uᴴ Ω.valᴴ, ← Matrix.mul_assoc Ω.valᴴ,
      complexUnitary_conjTranspose_mul, Matrix.one_mul, hU]
  have hProj : U₀ * U₀ᴴ + V * Vᴴ = 1 := by
    calc
      _ = Ω.val * (U * Uᴴ + Q * Qᴴ) * Ω.valᴴ := by
        rw [← hΩ]
        simp only [U₀, Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = _ := by rw [hQU, Matrix.mul_one, complexUnitary_mul_conjTranspose]
  have hε : (ε : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    intro he
    simp [he] at hScale
  have hCov (i : J[l]) : (flagConstraintCovariance (ginibreRingAmplitudeActive i) V).PosDef :=
    ginibreRingAmplitudeFrame_constraintGram_scaled_posDef hL (ginibreFramePhysicalPrefix x)
      (ginibreFramePhysicalPrefix_isUnit_det x) (ginibreRingFrameNormalScale_ne_zero l) i
  have hPin (t : P[k] → ℂ) : W * ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V (A t) =
      pin t := by
    unfold pin
    rw [← hΩ, ginibreSpatialMeanCost_amplitude_gauge Ω hE hΛ]
  have hPinNonneg (t : P[k] → ℂ) : 0 ≤ pin t := by
    rw [← hPin t]
    let M₀ := ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V
      (1 : Matrix (J[l] × F[k]) (J[l] × F[k]) ℂ) 1 (A t) 0
    have hEnergy := trace_re_ginibreRingSpatialFlagMean_adjoint_mul V (A t) hCov
    change (M₀ᴴ * M₀).trace.re = (1 / 3) * ginibreSpatialMeanCost ginibreRingAmplitudeBlock
      ginibreRingAmplitudeActive V (A t) at hEnergy
    have hNonneg := (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self M₀).trace_nonneg).1
    exact mul_nonneg hW.le (by linarith only [hEnergy, hNonneg])
  let C₀ := ‖(ginibreFramePhysicalJacobian x) ^ (k + 1)‖ * ‖G'.det / G₀.det‖ * P₀
  let K₀ := K * (1 + (j : ℝ)) + H / 8
  have hP : 0 ≤ P₀ := Finset.prod_nonneg (fun _ _ => by unfold b₀; positivity)
  have hC₀ : 0 ≤ C₀ := mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hP
  have hPoint (t : P[k] → ℂ) : ‖f t‖ ≤ C₀ * Real.exp (K₀ + pin t / 8) := by
    let B := (ε : ℂ)⁻¹ • T t
    have hTarget (i : J[l]) : (ε : ℂ) • (B - a i • (1 : M[k])) = A t i := by
      unfold B A
      rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hε, one_smul]
    have hDet := hBound hL hbL x hx s hs ξ hξ S Y rₛ hrₛ hrd hFields hAngles z B D a ε hDiag
      U₀ hU₀ hProj W H γ hW hScale hH hRatio hD
    dsimp only at hDet
    simp_rw [hTarget] at hDet
    have hEq := ginibreRingSpatialSpecialRadialFactor_amplitude_gauge Ω hE hΛ z
      (fun i => s • (1 : M[k]) + A t i) a ε Q U R Y
    rw [hΩ] at hEq
    have hDet' : ‖f t‖ ≤
        ‖(ginibreFramePhysicalJacobian x) ^ (k + 1)‖ * ‖G'.det / G₀.det‖ *
          Real.exp (K * (1 + (j : ℝ)) + θ * (c * (H + pin t / 3))) * P₀ := by
      unfold f
      rw [← hEq]
      erw [hPin t] at hDet
      exact hDet
    refine hDet'.trans ?_
    have hExp : θ * (c * (H + pin t / 3)) ≤ H / 8 + pin t / 8 := by
      rw [← mul_assoc]
      calc
        _ ≤ (1 / 8) * (H + pin t / 3) :=
          mul_le_mul_of_nonneg_right hθc (by linarith only [hH, hPinNonneg t])
        _ ≤ _ := by linarith only [hPinNonneg t]
    unfold C₀ K₀
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hExp])) hC₀
  have hTail := lintegral_ginibrePhysicalSpatialSchurEnergyTail_le_of_envelope hL x hb₁ hB₁ hW
    (fun i => z i - s) a ha ε hScale f (C := C₀) (K₀ := K₀) hC₀
  dsimp only at hTail
  have hReadPin (t : P[k] → ℂ) :
      W * ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive
        (ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x))
        (fun i => schurFlagUpperOfSpectral (fun j => z j - s) t - ((ε : ℂ) * a i) • (1 : M[k])) = pin t :=
    hPin t
  simp_rw [hReadPin] at hTail
  exact hTail hPoint r

end NHBandPoisson
