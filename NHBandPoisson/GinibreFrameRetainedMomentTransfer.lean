module

public import NHBandPoisson.GinibreFrameQuadraticTransferTail
public import NHBandPoisson.GinibreFrameTrueTangentMeasure
public import NHBandPoisson.GinibreFrameSmoothLikelihoodAgreement

/-! Uniform transfer from Gaussian tangent moments to the true retained frame law. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 3600000 in
theorem exists_ginibreFrameRetained_lintegral_le_gaussian (k : ℕ) {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ (W₀ : ℕ) (ε₀ η : ℝ) (C : ℝ≥0∞), 0<ε₀ ∧ 0<η ∧ C≠⊤ ∧
      ∀ {n W : ℕ}, 3≤n+1 → W₀≤W → 0<W →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (n+1:ℝ)/W≤η →
          ∀ {f : (GinibreHermitianComponent (k+1) → RingIncrements (n+1)) → ℝ≥0∞}, Measurable f →
            (∫⁻ x in ginibreFrameClippingBox (k:=k) (n:=n) ε, f x
              ∂ginibreFrameNormalizedTrueTangentMeasure k n W q)≤
              C*(∫⁻ x, f x^2 ∂ginibrePositiveFrameTangentGaussian (k+1) n q W)^(1/2:ℝ) := by
  obtain ⟨W₀,a,ha,hMass⟩ := exists_ginibreFrameTrueTangentMeasure_univ_bounds hδ hδ' k
  obtain ⟨ε₀,B,hε,_,hTilt⟩ := exists_integral_pow_ginibreFrameSmoothClosedLikelihood_le hδ hδ' k 2
  let C := 2*(ENNReal.ofReal B)^(1/2:ℝ)
  refine ⟨W₀,ε₀,min a 1,C,hε,lt_min ha zero_lt_one,
    ENNReal.mul_ne_top (by simp) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top),?_⟩
  intro n W hL hW₀ hW q ε hq hBulk hε₀ hCut hh f hf
  let T := ginibreFrameClippingBox (k:=k) (n:=n) ε
  let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
  let D (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :=
    ginibreFrameClosedLikelihood W q (ginibreFrameTangentFreeCoordinates x)
  let Y (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :=
    ginibreFrameSmoothClosedLikelihood ε q W x
  have hT : MeasurableSet T := measurableSet_ginibreFrameClippingBox _
  have hD : Measurable D := (measurable_ginibreFrameClosedLikelihood W q).comp
    measurable_ginibreFrameTangentFreeCoordinates
  have hW' : 0<(W:ℝ) := by exact_mod_cast hW
  have hInv : (ginibreFrameTrueTangentMeasure k n W q Set.univ)⁻¹≤2 :=
    (ENNReal.inv_le_inv.mpr (hMass hL hW₀ hW (hh.trans (min_le_left _ _)) hq hBulk).1).trans_eq (inv_inv _)
  obtain ⟨hI,hY⟩ := hTilt hL hq hBulk hW' hε₀ hCut (hh.trans (min_le_right _ _))
  have hD₂ : (∫⁻ x in T, D x^2 ∂μ)≤ENNReal.ofReal B := by
    rw [show (∫⁻ x in T, D x^2 ∂μ)=(∫⁻ x in T, ENNReal.ofReal (Y x^2) ∂μ) by
      apply setLIntegral_congr_fun hT
      intro x hx
      change D x^2=ENNReal.ofReal (Y x^2)
      have hYpos : 0≤Y x := (ginibreFrameScaledSmoothClosedLikelihood_pos 1 ε q W x).le.trans_eq
        (ginibreFrameScaledSmoothClosedLikelihood_one ε q W x)
      rw [ENNReal.ofReal_pow hYpos]
      change (ginibreFrameClosedLikelihood W q (ginibreFrameTangentFreeCoordinates x))^2=_
      rw [ginibreFrameClosedLikelihood_eq_smooth_of_box W x hx]]
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x ↦ sq_nonneg (Y x))]
    exact ENNReal.ofReal_le_ofReal hY
  change (∫⁻ x in T, f x ∂ginibreFrameNormalizedTrueTangentMeasure k n W q)≤_
  rw [setLIntegral_ginibreFrameNormalizedTrueTangentMeasure W q hT hf]
  exact (mul_le_mul' hInv ((ginibreLIntegral_mul_le_sq (μ.restrict T) hD.aemeasurable hf.aemeasurable).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hD₂ (by norm_num))
      (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num))))).trans_eq (by rw [mul_assoc])

end NHBandPoisson
