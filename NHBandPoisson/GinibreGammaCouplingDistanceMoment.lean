module

public import NHBandPoisson.GinibreGammaBlockMoments
public import NHBandPoisson.GinibreIndependentGaussianBlockCoupling
public import Mathlib.Analysis.MeanInequalitiesPow

/-! The norm of the difference between the equal-mass vector and the
Gaussian comparison has fixed moments of order (W^{-1/2}). -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

private theorem ginibreGammaCouplingDistance_pow_le
    {W L : ℕ} (hW : 0<W) (hL : 0<L) (m : ℕ)
    (y : Fin L→ℝ) (hy : ∀ i,0≤y i) (u : Fin L→Fin W→ℂ) (hu : ∀ i,directionLengthSq (u i)=1) :
    let N := (W:ℝ)*L
    let w := ginibreVectorOfBlockMass (fun i ↦ y i/N) u
    let v := ginibreVectorOfBlockMass (fun _ ↦ (L:ℝ)⁻¹) u
    let r := 2/Real.sqrt W
    ‖w-v‖^(2*m)≤r^(2*m)*((L:ℝ)⁻¹*∑ i,|(y i-W)/(2*Real.sqrt W)|^(2*m)) := by
  intro N w v r
  let F (i : Fin L) := (Real.sqrt (y i/W)-1)^2
  let G (i : Fin L) := |(y i-W)/(2*Real.sqrt W)|
  have hW' : 0<(W:ℝ) := Nat.cast_pos.mpr hW
  have hL' : 0<(L:ℝ) := Nat.cast_pos.mpr hL
  have hr : 0<r := div_pos (by norm_num) (Real.sqrt_pos.mpr hW')
  have hi (i : Fin L) : F i≤r^2*(G i)^2 := by
    have hz : 0≤y i/W := div_nonneg (hy i) hW'.le
    have hSqrt : |Real.sqrt (y i/W)-1|≤|y i/W-1| := by
      have h : y i/W-1=(Real.sqrt (y i/W)-1)*(Real.sqrt (y i/W)+1) := by nlinarith only [Real.sq_sqrt hz]
      conv_rhs => rw [h,abs_mul,abs_of_nonneg (by positivity : 0≤Real.sqrt (y i/W)+1)]
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith only [Real.sqrt_nonneg (y i/W)])
    have hScale : y i/W-1=r*((y i-W)/(2*Real.sqrt W)) := by
      have H := Real.sq_sqrt hW'.le
      unfold r
      field_simp [hW'.ne', (Real.sqrt_pos.mpr hW').ne']
      rw [H,mul_comm]
    rw [hScale,abs_mul,abs_of_pos hr] at hSqrt
    simpa only [F,G,sq_abs,mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) hSqrt 2
  have hMean := Real.pow_arith_mean_le_arith_mean_pow (Finset.univ : Finset (Fin L))
    (fun _ ↦ (L:ℝ)⁻¹) F (fun _ _ ↦ inv_nonneg.mpr hL'.le)
    (by simp [nsmul_eq_mul,hL'.ne']) (fun _ _ ↦ sq_nonneg _) m
  have hDist : ‖w-v‖^2=(L:ℝ)⁻¹*∑ i,F i :=
    norm_sq_ginibreGaussianBlockCoupling_sub_uniform hW hL y u hu
  rw [pow_mul,hDist,Finset.mul_sum]
  refine hMean.trans ?_
  calc
    _ ≤ ∑ i,(L:ℝ)⁻¹*(r^2*G i^2)^m := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (hi i) _) (inv_nonneg.mpr hL'.le)
    _ = _ := by
      simp only [mul_pow,← pow_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

set_option maxHeartbeats 5300000 in
theorem lintegral_ginibreGammaCouplingDistance_pow_le
    (L W : ℕ) (hL : 0<L) (hW : 0<W) (m : ℕ)
    (u : Fin L→Fin W→ℂ) (hu : ∀ i,directionLengthSq (u i)=1) :
    let N := (W:ℝ)*L
    let r := 2/Real.sqrt W
    let v := ginibreVectorOfBlockMass (fun _ ↦ (L:ℝ)⁻¹) u
    (∫⁻ y : Fin L→ℝ,ENNReal.ofReal (‖ginibreVectorOfBlockMass (fun i ↦ y i/N) u-v‖^(2*m))
      ∂Measure.pi (fun _ : Fin L ↦ gammaMeasure W 1))≤
        ENNReal.ofReal (r^(2*m))*(((2*m).factorial:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (1/2)))) := by
  intro N r v
  let μ := gammaMeasure W 1
  let μL := Measure.pi (fun _ : Fin L ↦ μ)
  let f (x : ℝ) := ENNReal.ofReal (|(x-W)/(2*Real.sqrt W)|^(2*m))
  let C := (((2*m).factorial:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (1/2))))
  let d := ENNReal.ofReal ((L:ℝ)⁻¹)
  have hW' : 0<(W:ℝ) := Nat.cast_pos.mpr hW
  have hL' : 0<(L:ℝ) := Nat.cast_pos.mpr hL
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure hW' zero_lt_one
  have hf : Measurable f := ((continuous_abs.measurable.comp ((measurable_id.sub_const _).div_const _)).pow_const _).ennreal_ofReal
  have hA (i : Fin L) : ∀ᵐ y ∂μL,0≤y i :=
    (measurePreserving_eval (μ:=fun _ : Fin L ↦ μ) i).quasiMeasurePreserving.ae
      (ae_realShapeGamma_nonneg W 1)
  have hP : ∀ᵐ y ∂μL,∀ i,0≤y i := ae_all_iff.mpr hA
  have hM (i : Fin L) : (∫⁻ y : Fin L→ℝ,f (y i) ∂μL)≤C := by
    rw [(measurePreserving_eval (μ:=fun _ : Fin L ↦ μ) i).lintegral_comp hf]
    exact lintegral_abs_pow_centeredGamma_le (by exact_mod_cast hW : 1≤(W:ℝ)) (2*m)
  refine (lintegral_mono_ae (g:=fun y ↦ ENNReal.ofReal (r^(2*m))*(∑ i,d*f (y i))) ?_).trans ?_
  · filter_upwards [hP] with y hy
    have h := ginibreGammaCouplingDistance_pow_le hW hL m y hy u hu
    apply (ENNReal.ofReal_le_ofReal h).trans_eq
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (inv_nonneg.mpr hL'.le),
      ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ pow_nonneg (abs_nonneg _) _),Finset.mul_sum]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul' le_rfl
  let g (i : Fin L) (y : Fin L→ℝ) := d*f (y i)
  have hg (i : Fin L) : Measurable (g i) := measurable_const.mul (hf.comp (measurable_pi_apply i))
  change (∫⁻ y,∑ i,g i y ∂μL)≤C
  rw [lintegral_finsetSum _ fun i _ ↦ hg i]
  calc
    _ = ∑ i,d*(∫⁻ y : Fin L→ℝ,f (y i) ∂μL) := by
      apply Finset.sum_congr rfl
      intro i _
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ∑ _ : Fin L,d*C := Finset.sum_le_sum fun i _ ↦ mul_le_mul' le_rfl (hM i)
    _ = C := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
        show (L:ℝ≥0∞)*d=1 by
          change (L:ℝ≥0∞)*ENNReal.ofReal ((L:ℝ)⁻¹)=1
          rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),mul_inv_cancel₀ hL'.ne',ENNReal.ofReal_one],one_mul]

end NHBandPoisson
