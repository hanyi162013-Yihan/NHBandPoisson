module

public import NHBandPoisson.CrossoverSchurPinGaussianGrowthTail

/-! A uniform-in-degree tail estimate for the actual canonical
determinant. Its Gaussian regression energy cancels against the
precision of the pin, leaving the aspect ratio and one inverse norm. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ComplexOrder NNReal ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "U[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

theorem canonicalRankTwoPin_mean_cost {l : ℕ} (hL : 3 ≤ l+1) (x : U[l]) :
    let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let Q := ginibreGramBlockAmplitude B
    (∀ i, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef) ∧
    ∀ H : M, ginibreFlagMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q H =
      ginibreRingPhysicalSchurCost x H := by
  intro B Q
  let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
  obtain ⟨_,_,hInv,hGram⟩ := ginibreCanonicalConeFrame_aligned x
  obtain ⟨Ω,hΩ,hE,hΛ⟩ := exists_ginibreRingAmplitudeGauge_of_site_grams Q V hInv hGram
  have hC (i : J[l]) : flagConstraintCovariance (ginibreRingAmplitudeActive i) V =
      flagConstraintCovariance (ginibreRingAmplitudeActive i) Q := by
    simpa only [hΩ,hΛ] using flagConstraintCovariance_ambientUnitary Ω (ginibreRingAmplitudeActive i) Q
  have hB (i : J[l]) : Vᴴ*ginibreRingAmplitudeBlock i*V = Qᴴ*ginibreRingAmplitudeBlock i*Q := by
    simpa only [hΩ,hE,flagConstraintCovariance] using flagConstraintCovariance_ambientUnitary Ω (ginibreRingAmplitudeBlock i) Q
  refine ⟨fun i ↦ (hC i) ▸ ginibreRingAmplitudeFrame_constraintGram_scaled_posDef hL _
    (ginibreFramePhysicalPrefix_isUnit_det x) (ginibreRingFrameNormalScale_ne_zero l) i,?_⟩
  intro H
  rw [ginibreRingPhysicalSchurCost_eq_flagMeanCost hL]
  change ginibreFlagMeanCost _ _ Q H = ginibreFlagMeanCost _ _ V H
  simp only [ginibreFlagMeanCost,hB,hC]

/-- The centered pin Gaussian is the one in the canonical Wick formula.
For each invertible base matrix the squared determinant has an explicit
open-tail bound. The prefactor is its base squared determinant and
the coefficient of the inverse norm squared is 64 l/(3 W). -/
theorem setLIntegral_canonicalRankTwo_special_pin_tail_preconditioned {l : ℕ} (hL : 3 ≤ l+1) (x : U[l])
    {W : ℝ} (hW : 0 < W) (z : F → ℂ) (A : M) (X : J[l] → M) (Y : J[l] → ComplexUnitary F)
    (D : Matrix (GinibreDualityFlavorIndex (2*l) 2) (GinibreDualityFlavorIndex (2*l) 2) ℂ)
    (hD : IsUnit D.det) {R : ℝ} (hR : 0 ≤ R) :
    let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let Q := ginibreGramBlockAmplitude B
    let U := ginibreGramBlockComplement B
    let H : M := !![0,1;0,0]
    let P := ginibreRingPhysicalSchurCost x H
    let C := crossoverSchurPinSpecialMatrix z A Q U X Y
    crossoverSchurPinHS (D⁻¹*C) ≤ Real.sqrt (Fintype.card (GinibreDualityFlavorIndex (2*l) 2):ℝ) →
    (∫⁻ u in {v : ℂ | R < ‖v‖}, ENNReal.ofReal (‖ginibreRingSpecialRadialFactor z (A+u • H) Q U X Y‖^2)
      ∂circularGaussian (Real.toNNReal ((2*(W*P))⁻¹))) ≤
      ENNReal.ofReal (2*‖D.det‖^2*Real.exp (64*(l:ℝ)/(3*W)*‖D⁻¹‖^2-W*P*R^2/2)) := by
  intro B Q U H P C hBase
  obtain ⟨_,_,_,hPrec,hPE,_⟩ := exists_rankTwoPhysicalSchurTriangular_gaussian_with_precision x
  have hP : 0 < P := hPrec.trans_eq hPE
  obtain ⟨hCov,hCost⟩ := canonicalRankTwoPin_mean_cost hL x
  have hU : Uᴴ*U=1 := (ginibreCanonicalConeFrame_aligned x).1
  let a := Real.sqrt (8*(l:ℝ))*‖D⁻¹‖*Real.sqrt ((4/3)*P)
  let f (u : ℂ) := ginibreRingSpecialRadialFactor z (A+u • H) Q U X Y
  have hcard : (Fintype.card (GinibreDualityFlavorIndex (2*l) 2):ℝ) = 8*(l:ℝ) := by
    simp [GinibreDualityFlavorIndex,GinibreFlavorIndex]; ring
  have hf (u : ℂ) : ‖f u‖ ≤ ‖D.det‖*Real.exp (a*‖u‖) := by
    have hh := norm_ginibreRingSpecialRadialFactor_pin_le_preconditioned z A H Q U X Y hU hCov D hD hBase u
    dsimp only at hh
    rw [hcard,hCost] at hh
    norm_num only [Nat.cast_ofNat] at hh
    simpa only [show (2:ℝ)*2/3 = 4/3 by norm_num] using hh
  let σ := Real.toNNReal ((2*(W*P))⁻¹)
  have hσ : 0 < σ := Real.toNNReal_pos.mpr (by positivity)
  have hσeq : (σ:ℝ) = (2*(W*P))⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hh := setLIntegral_crossoverSchurPin_normSq_tail_of_growth hσ a (norm_nonneg D.det) f hf hR
  apply hh.trans_eq
  congr 2
  congr 1
  rw [hσeq]
  dsimp only [a]
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem setLIntegral_canonicalRankTwo_special_pin_tail {l : ℕ} (hL : 3 ≤ l+1) (x : U[l])
    {W : ℝ} (hW : 0 < W) (z : F → ℂ) (A : M) (X : J[l] → M) (Y : J[l] → ComplexUnitary F)
    {R : ℝ} (hR : 0 ≤ R) :
    let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let Q := ginibreGramBlockAmplitude B
    let U := ginibreGramBlockComplement B
    let H : M := !![0,1;0,0]
    let P := ginibreRingPhysicalSchurCost x H
    let C := crossoverSchurPinSpecialMatrix z A Q U X Y
    IsUnit C.det →
    (∫⁻ u in {v : ℂ | R < ‖v‖}, ENNReal.ofReal (‖ginibreRingSpecialRadialFactor z (A+u • H) Q U X Y‖^2)
      ∂circularGaussian (Real.toNNReal ((2*(W*P))⁻¹))) ≤
      ENNReal.ofReal (2*‖C.det‖^2*Real.exp (64*(l:ℝ)/(3*W)*‖C⁻¹‖^2-W*P*R^2/2)) := by
  intro B Q U H P C hInv
  have hBase : crossoverSchurPinHS (C⁻¹*C) ≤ Real.sqrt (Fintype.card (GinibreDualityFlavorIndex (2*l) 2):ℝ) := by
    rw [Matrix.nonsing_inv_mul _ hInv]
    simp [crossoverSchurPinHS,ginibreComplexFrobeniusSq_eq_trace_re]
  exact setLIntegral_canonicalRankTwo_special_pin_tail_preconditioned hL x hW z A X Y C hInv hR hBase

end NHBandPoisson
