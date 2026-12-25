module

public import NHBandPoisson.HolomorphicDiskBounds

/-! A bounded Gaussian cost changes the local holomorphic estimates by
universal constants. -/

@[expose] public section

open MeasureTheory Metric Set Real

namespace NHBandPoisson

noncomputable def gaussianHolomorphicWeight (a : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  Real.exp (-a*‖z‖^2)*‖f z‖^2

theorem continuous_gaussianHolomorphicWeight (a : ℝ) {f : ℂ → ℂ} (hf : Continuous f) :
    Continuous (gaussianHolomorphicWeight a f) := by
  unfold gaussianHolomorphicWeight
  fun_prop

theorem gaussianHolomorphicWeight_nonneg (a : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    0≤gaussianHolomorphicWeight a f z := by unfold gaussianHolomorphicWeight; positivity

theorem gaussianHolomorphicWeight_zero (a : ℝ) (f : ℂ → ℂ) :
    gaussianHolomorphicWeight a f 0=‖f 0‖^2 := by simp [gaussianHolomorphicWeight]

noncomputable def gaussianHolomorphicDiskScale (R : ℝ) : ℝ :=
  Real.exp 24/(3*π*R^2/8)

theorem gaussianHolomorphicDiskScale_nonneg (R : ℝ) : 0≤gaussianHolomorphicDiskScale R := by
  unfold gaussianHolomorphicDiskScale
  positivity

set_option maxHeartbeats 550000 in
theorem gaussianHolomorphic_variation_le_diskIntegral {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {a R : ℝ} (ha : 0≤a) (hR : 0<R) (hScale : a*R^2≤24) {ζ : ℂ} (hζ : ‖ζ‖≤R/2) :
    let G := gaussianHolomorphicWeight a f
    let H := gaussianHolomorphicDiskScale R*(∫ w in ball (0:ℂ) R, G w)
    G 0≤H ∧ |G ζ-G 0|≤124*(‖ζ‖/R)*H := by
  let G := gaussianHolomorphicWeight a f
  let H₀ := (∫ w in ball (0:ℂ) R, ‖f w‖^2)/(3*π*R^2/8)
  let H := gaussianHolomorphicDiskScale R*(∫ w in ball (0:ℂ) R, G w)
  have h₀ : 0≤H₀ := div_nonneg (integral_nonneg (fun _ ↦ sq_nonneg _)) (by positivity)
  have hH : H₀≤H := by
    have hInt₁ : IntegrableOn (fun w ↦ ‖f w‖^2) (ball (0:ℂ) R) (volume : Measure ℂ) :=
      ((hf.continuous.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have hInt₂ : IntegrableOn (fun w ↦ Real.exp 24*G w) (ball (0:ℂ) R) (volume : Measure ℂ) :=
      (((continuous_gaussianHolomorphicWeight a hf.continuous).const_mul (Real.exp 24)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have h := setIntegral_mono_on hInt₁ hInt₂ measurableSet_ball (fun w hw ↦ by
      have hw' : ‖w‖≤R := (show ‖w‖<R by simpa [mem_ball,dist_zero_right] using hw).le
      have hm : a*‖w‖^2≤24 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw' 2) ha).trans hScale
      unfold G gaussianHolomorphicWeight
      rw [← mul_assoc,← Real.exp_add]
      exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp (by linarith)))
    rw [integral_const_mul] at h
    have hD : 0<3*π*R^2/8 := by positivity
    apply (div_le_iff₀ hD).mpr
    unfold H gaussianHolomorphicDiskScale
    convert h using 1
    field_simp [hD.ne']
  obtain ⟨hCenter,hZ,hDiff⟩ := holomorphic_sq_variation_le_diskIntegral hf hR hζ
  change ‖f 0‖^2≤H₀ at hCenter
  change ‖f ζ‖^2≤9*H₀ at hZ
  change |‖f ζ‖^2-‖f 0‖^2|≤16*(‖ζ‖/R)*H₀ at hDiff
  change G 0≤H ∧ |G ζ-G 0|≤124*(‖ζ‖/R)*H
  have hG₀ : G 0=‖f 0‖^2 := gaussianHolomorphicWeight_zero a f
  refine ⟨hG₀ ▸ hCenter.trans hH,?_⟩
  have hExp : 0≤1-Real.exp (-a*‖ζ‖^2) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg _)))
  have hCost : 1-Real.exp (-a*‖ζ‖^2)≤12*(‖ζ‖/R) := by
    have hζ₀ := norm_nonneg ζ
    have hMinor : a*‖ζ‖^2≤(a*R^2/2)*(‖ζ‖/R) := by
      rw [show a*R^2/2*(‖ζ‖/R)=(a*R^2/2*‖ζ‖)/R by ring]
      apply (le_div_iff₀ hR).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hζ (show 0≤a*‖ζ‖*R by positivity)]
    calc
      _ ≤ a*‖ζ‖^2 := by linarith only [Real.add_one_le_exp (-a*‖ζ‖^2)]
      _ ≤ _ := hMinor.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have he : |G ζ-‖f ζ‖^2|=(1-Real.exp (-a*‖ζ‖^2))*‖f ζ‖^2 := by
    unfold G gaussianHolomorphicWeight
    rw [show Real.exp (-a*‖ζ‖ ^ 2)*‖f ζ‖ ^ 2-‖f ζ‖ ^ 2=
      -((1-Real.exp (-a*‖ζ‖^2))*‖f ζ‖^2) by ring,abs_neg,abs_of_nonneg (by positivity)]
  rw [hG₀]
  calc
    _ ≤ |G ζ-‖f ζ‖^2|+|‖f ζ‖^2-‖f 0‖^2| := abs_sub_le _ _ _
    _ ≤ (12*(‖ζ‖/R))*(9*H₀)+(16*(‖ζ‖/R))*H₀ := by
      rw [he]
      exact add_le_add (mul_le_mul hCost hZ (sq_nonneg _) (by positivity)) hDiff
    _ = (124*(‖ζ‖/R))*H₀ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hH (by positivity)

end NHBandPoisson
