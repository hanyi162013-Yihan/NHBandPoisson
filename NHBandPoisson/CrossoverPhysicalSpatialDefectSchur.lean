module

public import NHBandPoisson.CrossoverPhysicalSpatialDefectMass
public import NHBandPoisson.CrossoverSpatialSchurEnergyTail
public import NHBandPoisson.GinibrePhysicalFrameEnvelopeMoments
public import NHBandPoisson.GinibreFrameEnergyMoments

/-! The spatial pin absorbs the strict Schur dependence of the
mixed defect multiplier, leaving an explicit frame factor. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal BigOperators ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "P[" k "]" => FlagLowerEntry (k+1)
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

set_option maxHeartbeats 8500000 in
theorem lintegral_crossoverSpatialDefectWeightedStrict_le {k l : ℕ} (hL : 3 ≤ l+1)
    (x : X[k,l]) {b W τ θ K C T₀ D₀ A₀ : ℝ} (hb : 0 < b)
    (hB : ∀ i, ‖ginibreFramePhysicalPrefix x i‖ ≤ b) (hW : 0 < W)
    (hθ : 0 ≤ θ) (hRatio : (l+1:ℝ)/W ≤ T₀) (hθT : θ*(2*(k+1:ℝ)*T₀) ≤ 1/8)
    (hD₀ : 0 ≤ D₀) (z : F[k] → ℂ) (D : M[k]) (a : J[l] → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ A₀) (hD : ∀ i, ginibreHilbertSchmidtSq (D-a i • (1:M[k])) ≤ D₀)
    (ε : ℝ) (hScale : W*(l+1:ℝ)*ε^2 = 1)
    (f : (P[k] → ℂ) → ℝ≥0∞) (m : ℝ≥0∞) (hm : m ≠ ⊤) :
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    let T (t : P[k] → ℂ) := schurFlagUpperOfSpectral z t
    let B (t : P[k] → ℂ) := (ε:ℂ)⁻¹ • T t
    let X₀ (t : P[k] → ℂ) := W*ginibreRingPhysicalSchurCost x (T t)
    let X₁ (t : P[k] → ℂ) := W*ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V
      (fun i => T t - ((ε:ℂ)*a i) • (1:M[k]))
    let j := ginibreFrameTangentGreedyIntervalCount τ x
    let K₀ := K*(1+(j:ℝ)) + C*(1+ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)) + D₀/8
    (∀ t, f t ≤ ENNReal.ofReal (crossoverSpatialDefectFrameFactor x (B t) D a ε τ θ K C)*m) →
    ∀ s : ℝ,
      (ENNReal.ofReal (((l+1:ℝ)*W)/Real.pi))^Fintype.card P[k] *
        (∫⁻ t in {t : P[k] → ℂ | s ≤ X₀ t}, ENNReal.ofReal (Real.exp (-X₁ t))*f t) ≤
      m * ENNReal.ofReal (‖(ginibreFramePhysicalJacobian x)^(k+1)‖ *
        Real.exp (K₀ + (21/2)*(k+1:ℝ)*A₀^2 - s/5) * (2*b^2)^Fintype.card P[k]) := by
  intro V T B X₀ X₁ j K₀ hF s
  have hε : (ε:ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    intro he
    simp [he] at hScale
  have hCov (i : J[l]) : (flagConstraintCovariance (ginibreRingAmplitudeActive i) V).PosDef :=
    ginibreRingAmplitudeFrame_constraintGram_scaled_posDef hL (ginibreFramePhysicalPrefix x)
      (ginibreFramePhysicalPrefix_isUnit_det x) (ginibreRingFrameNormalScale_ne_zero l) i
  let Q := ‖(ginibreFramePhysicalJacobian x)^(k+1)‖
  have hPin (t : P[k] → ℂ) :
      W*ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V
        (fun i => (ε:ℂ) • (B t-a i • (1:M[k]))) = X₁ t := by
    have hT (i : J[l]) : (ε:ℂ) • (B t-a i • (1:M[k])) = T t-((ε:ℂ)*a i) • (1:M[k]) := by
      unfold B
      rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hε, one_smul]
    simp_rw [hT]
    rfl
  have hPin₀ (t : P[k] → ℂ) : 0 ≤ X₁ t := by
    rw [← hPin]
    let F := ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V
      (1 : Matrix (J[l] × F[k]) (J[l] × F[k]) ℂ) 1 (fun i => (ε:ℂ) • (B t-a i • (1:M[k]))) 0
    have h := trace_re_ginibreRingSpatialFlagMean_adjoint_mul V
      (fun i => (ε:ℂ) • (B t-a i • (1:M[k]))) hCov
    change (Fᴴ*F).trace.re = (1/3)*ginibreSpatialMeanCost ginibreRingAmplitudeBlock
      ginibreRingAmplitudeActive V (fun i => (ε:ℂ) • (B t-a i • (1:M[k]))) at h
    exact mul_nonneg hW.le
      (by linarith only [h,(Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self F).trace_nonneg).1])
  have hFrame (t : P[k] → ℂ) :
      crossoverSpatialDefectFrameFactor x (B t) D a ε τ θ K C ≤ Q*Real.exp (K₀+X₁ t/8) := by
    have h := ginibreRingSpatialResidual_scale_le V (B t) D a ε W hW hScale hCov hD₀ hRatio hD
    dsimp only at h
    rw [hPin] at h
    have hθ₀ := mul_le_mul_of_nonneg_left h hθ
    have hθ' := mul_le_mul_of_nonneg_right hθT (add_nonneg hD₀ (div_nonneg (hPin₀ t) (show 0 ≤ (3:ℝ) by norm_num)))
    have he :
        θ*((l+1:ℝ)*ginibreComplexFrobeniusSq (ginibreRingSpatialResidualBySite V (B t) D a ε)) ≤
        D₀/8+X₁ t/8 := by
      nlinarith only [hθ₀,hθ',hPin₀ t]
    unfold crossoverSpatialDefectFrameFactor
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    change K*(1+(j:ℝ)) + θ*((l+1:ℝ)*ginibreComplexFrobeniusSq
        (ginibreRingSpatialResidualBySite V (B t) D a ε)) +
      C*(1+ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)) ≤ _
    unfold K₀
    linarith only [he]
  let f' (t : P[k] → ℂ) : ℂ := (f t).toReal
  have hFin (t : P[k] → ℂ) : f t ≠ ⊤ :=
    ne_of_lt ((hF t).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.lt_top))
  have hFF (t : P[k] → ℂ) : ‖f' t‖ ≤ (m.toReal*Q)*Real.exp (K₀+X₁ t/8) := by
    have he := (hF t).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (hFrame t)) le_rfl)
    have hB₀ : 0 ≤ Q*Real.exp (K₀+X₁ t/8) := by unfold Q; positivity
    have hTo := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm) he
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB₀] at hTo
    unfold f'
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact hTo.trans_eq (by ring)
  have hInt := lintegral_ginibrePhysicalSpatialSchurEnergyTail_le_of_envelope hL x hb hB hW z a ha ε
    hScale f' (C := m.toReal*Q) (K₀ := K₀) (by unfold Q; positivity) hFF s
  change _ * (∫⁻ t in {t : P[k] → ℂ | s ≤ X₀ t},
    ENNReal.ofReal (Real.exp (-X₁ t)*‖f' t‖)) ≤
    ENNReal.ofReal ((m.toReal*Q)*Real.exp (K₀+(21/2)*(k+1:ℝ)*A₀^2-s/5)*(2*b^2)^Fintype.card P[k]) at hInt
  have hf' (t : P[k] → ℂ) : ENNReal.ofReal (‖f' t‖) = f t := by
    unfold f'
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hFin t)]
  simp_rw [ENNReal.ofReal_mul (Real.exp_nonneg _), hf'] at hInt
  have he : ENNReal.ofReal ((m.toReal*Q)*Real.exp (K₀+(21/2)*(k+1:ℝ)*A₀^2-s/5)*(2*b^2)^Fintype.card P[k]) =
      m * ENNReal.ofReal (Q*Real.exp (K₀+(21/2)*(k+1:ℝ)*A₀^2-s/5)*(2*b^2)^Fintype.card P[k]) := by
    rw [show (m.toReal*Q)*Real.exp (K₀+(21/2)*(k+1:ℝ)*A₀^2-s/5)*(2*b^2)^Fintype.card P[k] =
      m.toReal*(Q*Real.exp (K₀+(21/2)*(k+1:ℝ)*A₀^2-s/5)*(2*b^2)^Fintype.card P[k]) by ring,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hm]
  exact hInt.trans_eq he

end NHBandPoisson
