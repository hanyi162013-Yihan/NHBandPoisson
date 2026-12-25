module

public import NHBandPoisson.CrossoverPhysicalDefectStrictReserve
public import NHBandPoisson.CrossoverSpatialPinEnergy

/-! The strict Schur reserve in the translated positive action absorbs
the determinant residue and integrates with only a fixed power of length. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ENNReal BigOperators Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "P" => FlagLowerEntry (k+1)
local notation "X" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)

set_option maxHeartbeats 4300000 in
theorem lintegral_crossoverBulkStrictReserve_le (hL : 3≤l+1) (x : X)
    {W H η θ D₀ ε : ℝ} (hW : 0<W) (hH : (l+1:ℝ)/W≤H) (hη : 0<η) (hθ : 0≤θ)
    (hθ' : 2*θ*(k+1:ℝ)*H/3≤η/2) (hD₀ : 0≤D₀) (hScale : W*(l+1:ℝ)*ε^2=1)
    (z : F→ℂ) (D : M) (hD : ginibreHilbertSchmidtSq D≤D₀) :
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    let C (t : P→ℂ) := schurFlagUpperOfSpectral z t
    let R (t : P→ℂ) := ginibreRingSpatialResidualBySite V ((ε:ℂ)⁻¹ • C t) D 0 ε
    ENNReal.ofReal (((l+1:ℝ)*W)/Real.pi)^Fintype.card P *
      (∫⁻ t : P→ℂ,ENNReal.ofReal (Real.exp
        (θ*((l+1:ℝ)*ginibreComplexFrobeniusSq (R t))-W*η*ginibreRingPhysicalSchurCost x (C t)))) ≤
      ENNReal.ofReal (Real.exp (θ*(2*(k+1:ℝ)*H*D₀)) *
        (2*((l+1:ℝ)*(k+1:ℝ))/η)^Fintype.card P) := by
  intro V C R
  let N := (l+1:ℝ)*W
  let b := Real.sqrt ((l+1:ℝ)*(k+1:ℝ))
  let E := Real.exp (θ*(2*(k+1:ℝ)*H*D₀))
  let g (t : P→ℂ) := ENNReal.ofReal (Real.exp (-(η*N/(l+1:ℝ))*
    ginibreRingPhysicalSchurCost x (C t)/2))
  have hN : 0<N := by unfold N; positivity
  have hb : 0<b := by unfold b; positivity
  have hε : (ε:ℂ)≠0 := by
    intro h
    rw [Complex.ofReal_eq_zero] at h
    simp [h] at hScale
  have hCov (i : J) : (flagConstraintCovariance (ginibreRingAmplitudeActive i) V).PosDef :=
    ginibreRingAmplitudeFrame_constraintGram_scaled_posDef hL (ginibreFramePhysicalPrefix x)
      (ginibreFramePhysicalPrefix_isUnit_det x) (ginibreRingFrameNormalScale_ne_zero l) i
  have hPoint (t : P→ℂ) :
      ENNReal.ofReal (Real.exp (θ*((l+1:ℝ)*ginibreComplexFrobeniusSq (R t))-
        W*η*ginibreRingPhysicalSchurCost x (C t))) ≤ ENNReal.ofReal E*g t := by
    have hR := ginibreRingSpatialResidual_scale_le V ((ε:ℂ)⁻¹ • C t) D 0 ε W hW hScale hCov
      hD₀ hH (by intro i; simpa only [Pi.zero_apply,zero_smul,sub_zero] using hD)
    dsimp only at hR
    have hT (i : J) : (ε:ℂ) • ((ε:ℂ)⁻¹ • C t-(0:J→ℂ) i • (1:M))=C t := by
      simp only [Pi.zero_apply,zero_smul,sub_zero,smul_smul,mul_inv_cancel₀ hε,one_smul]
    simp_rw [hT] at hR
    change (l+1:ℝ)*ginibreComplexFrobeniusSq (R t) ≤
      2*(k+1:ℝ)*H*(D₀+W*ginibreFlagMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V (C t)/3) at hR
    rw [← ginibreRingPhysicalSchurCost_eq_flagMeanCost hL x] at hR
    unfold E g
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hScale' : η*N/(l+1:ℝ)=W*η := by
      unfold N
      rw [show η*((l+1:ℝ)*W)=(W*η)*(l+1:ℝ) by ring,
        mul_div_cancel_right₀ _ (by positivity)]
    rw [hScale']
    have h₁ := mul_le_mul_of_nonneg_left hR hθ
    have h₂ := mul_le_mul_of_nonneg_right hθ'
      (mul_nonneg hW.le (ginibreRingPhysicalSchurCost_nonneg x (C t)))
    nlinarith only [h₁,h₂]
  have hG := lintegral_ginibreRingPhysicalSchurGaussian_le x z (N:=η*N)
    (mul_pos hη hN) hb (norm_ginibreFramePhysicalPrefix_le_normalized_mass x)
  change ENNReal.ofReal (η*N/Real.pi)^Fintype.card P*(∫⁻ t,g t)≤_ at hG
  change ENNReal.ofReal (N/Real.pi)^Fintype.card P*_≤_
  refine (mul_le_mul' le_rfl (lintegral_mono hPoint)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hVol : ENNReal.ofReal (N/Real.pi)^Fintype.card P =
      ENNReal.ofReal (η⁻¹)^Fintype.card P*ENNReal.ofReal (η*N/Real.pi)^Fintype.card P := by
    rw [← mul_pow,← ENNReal.ofReal_mul (inv_nonneg.mpr hη.le),← mul_div_assoc,← mul_assoc,
      inv_mul_cancel₀ hη.ne',one_mul]
  rw [hVol]
  calc
    _ = ENNReal.ofReal E*ENNReal.ofReal (η⁻¹)^Fintype.card P*
        (ENNReal.ofReal (η*N/Real.pi)^Fintype.card P*(∫⁻ t,g t)) := by ac_rfl
    _ ≤ _ := (mul_le_mul' le_rfl hG).trans_eq (by
      rw [← ENNReal.ofReal_pow (inv_nonneg.mpr hη.le),mul_assoc,
        ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hη.le) _),
        ← mul_pow,← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 2
      unfold b
      rw [Real.sq_sqrt (by positivity)]
      ring)

end NHBandPoisson
