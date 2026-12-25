module

public import NHBandPoisson.GrowingDensityPinnedBetaTail
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation of the pin's partition in the missing-direction
coordinate and the resulting exponential bound in the two branches. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω]

def growingDensityPinPartition (μ : Measure Ω) (w : ℝ) (t : Ω → ℝ) (u : ℝ) : ℝ :=
  ∫ y, Real.exp (u*w*t y) ∂μ

theorem integrable_growingDensityPinPartition_exp (μ : Measure Ω) [IsFiniteMeasure μ]
    {w T : ℝ} (hw : 0 ≤ w) {t : Ω → ℝ} (ht : Measurable t)
    (htRange : ∀ᵐ y ∂μ, 0 ≤ t y ∧ t y ≤ T) (u : ℝ) :
    Integrable (fun y ↦ Real.exp (u*w*t y)) μ := by
  apply (integrable_const (Real.exp (|u| * w*T))).mono'
    ((by fun_prop : Measurable (fun y ↦ Real.exp (u*w*t y))).aestronglyMeasurable)
  filter_upwards [htRange] with y hy
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self u) hw) hy.1).trans
    (mul_le_mul_of_nonneg_left hy.2 (mul_nonneg (abs_nonneg _) hw))

theorem hasDerivAt_growingDensityPinPartition (μ : Measure Ω) [IsFiniteMeasure μ]
    {w T : ℝ} (hw : 0 ≤ w) (hT : 0 ≤ T) {t : Ω → ℝ} (ht : Measurable t)
    (htRange : ∀ᵐ y ∂μ, 0 ≤ t y ∧ t y ≤ T) (u : ℝ) :
    Integrable (fun y ↦ (w*t y)*Real.exp (u*w*t y)) μ ∧
      HasDerivAt (growingDensityPinPartition μ w t)
        (∫ y, (w*t y)*Real.exp (u*w*t y) ∂μ) u := by
  let F (v : ℝ) (y : Ω) := Real.exp (v*w*t y)
  let D (v : ℝ) (y : Ω) := (w*t y)*F v y
  let b := w*T*Real.exp ((|u|+1)*w*T)
  have hF (v : ℝ) : Measurable (F v) := by unfold F; fun_prop
  have hD : Measurable (D u) := (measurable_const.mul ht).mul (hF u)
  have hDiff (v : ℝ) (y : Ω) : HasDerivAt (fun a ↦ F a y) (D v y) v := by
    have h := ((hasDerivAt_id v).mul_const w).mul_const (t y)
    simpa [F,D,mul_comm] using h.exp
  have hBound : ∀ᵐ y ∂μ, ∀ v∈Metric.ball u 1, ‖D v y‖ ≤ b := by
    filter_upwards [htRange] with y hy
    intro v hv
    have hDist : |v-u| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hv
    have hV : v ≤ |u|+1 := by linarith [(abs_lt.mp hDist).2,le_abs_self u]
    have hA : v*w*t y ≤ (|u|+1)*w*T :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV hw) hy.1).trans
        (mul_le_mul_of_nonneg_left hy.2 (mul_nonneg (by positivity) hw))
    have hB : w*t y ≤ w*T := mul_le_mul_of_nonneg_left hy.2 hw
    unfold D F b
    rw [Real.norm_of_nonneg (by positivity [hy.1])]
    exact mul_le_mul hB (Real.exp_le_exp.mpr hA) (Real.exp_nonneg _) (mul_nonneg hw hT)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D)
    (Metric.ball_mem_nhds u zero_lt_one)
    (.of_forall fun v ↦ (hF v).aestronglyMeasurable)
    (integrable_growingDensityPinPartition_exp μ hw ht htRange u)
    hD.aestronglyMeasurable hBound (integrable_const b) (.of_forall fun y v _ ↦ hDiff v y)

theorem growingDensityPinPartition_pos (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ]
    {w T : ℝ} (hw : 0 ≤ w) {t : Ω → ℝ} (ht : Measurable t)
    (htRange : ∀ᵐ y ∂μ, 0 ≤ t y ∧ t y ≤ T) (u : ℝ) :
    0 < growingDensityPinPartition μ w t u :=
  integral_exp_pos (integrable_growingDensityPinPartition_exp μ hw ht htRange u)

theorem growingDensityPinPartition_ratio (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ]
    {w T c : ℝ} (hw : 0 ≤ w) (hT : 0 ≤ T) {t : Ω → ℝ} (ht : Measurable t)
    (htRange : ∀ᵐ y ∂μ, 0 ≤ t y ∧ t y ≤ T)
    (hMargin : ∀ u ∈ Ioo (0:ℝ) 1, (1-u)*(∫ y, t y*Real.exp (u*w*t y) ∂μ) ≤
      (1-c)*growingDensityPinPartition μ w t u) :
    ∀ u ∈ Ioo (0:ℝ) 1,
      let Z := growingDensityPinPartition μ w t
      1 ≤ Z u/Z 0 ∧ Z u/Z 0 ≤ (1-u)^(-w*(1-c)) := by
  let Z := growingDensityPinPartition μ w t
  let d (u : ℝ) := (∫ y, (w*t y)*Real.exp (u*w*t y) ∂μ) / Z u
  have hD := hasDerivAt_growingDensityPinPartition μ hw hT ht htRange
  have hPos := growingDensityPinPartition_pos μ hw ht htRange
  have hZ : Continuous Z := continuous_iff_continuousAt.mpr fun u ↦ (hD u).2.continuousAt
  simp_rw [neg_mul]
  refine growingDensityPinnedBeta_partitionRatio (K:=w*(1-c)) (d:=d) hZ.continuousOn
    (fun u _ ↦ hPos u) ?_ ?_
  · intro u _
    simpa only [d, div_eq_mul_inv, mul_comm] using ((hD u).2.log (hPos u).ne')
  · intro u hu
    have hNum : 0 ≤ ∫ y, (w*t y)*Real.exp (u*w*t y) ∂μ :=
      integral_nonneg_of_ae (htRange.mono fun y hy ↦ by positivity [hy.1])
    refine ⟨div_nonneg hNum (hPos u).le, ?_⟩
    unfold d
    rw [← mul_div_assoc, div_le_iff₀ (hPos u)]
    change (1-u)*(∫ y, (w*t y)*Real.exp (u*w*t y) ∂μ) ≤ w*(1-c)*Z u
    have hInt : (∫ y, (w*t y)*Real.exp (u*w*t y) ∂μ) =
        w*(∫ y, t y*Real.exp (u*w*t y) ∂μ) := by
      simp only [mul_assoc,integral_const_mul]
    rw [hInt]
    calc
      _ = w*((1-u)*(∫ y, t y*Real.exp (u*w*t y) ∂μ)) := mul_left_comm _ _ _
      _ ≤ w*((1-c)*Z u) := mul_le_mul_of_nonneg_left (hMargin u hu) hw
      _ = _ := (mul_assoc _ _ _).symm

/-- Step 2 for the distinguished `(a,b) = (1,0)` branch or the
transverse `(a,b) = (0,1)` branch. -/
theorem growingDensityPinPartition_branch_tail (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ]
    {W a b : ℕ} (hW : 2 ≤ W) (hab : a+b=1) {T c : ℝ} (hc : 0 < c)
    (hWidth : 4 ≤ c*(W:ℝ)) (hT : 0 ≤ T) {t : Ω → ℝ} (ht : Measurable t)
    (htRange : ∀ᵐ y ∂μ, 0 ≤ t y ∧ t y ≤ T)
    (hMargin : ∀ u ∈ Ioo (0:ℝ) 1, (1-u)*(∫ y, t y*Real.exp (u*(W:ℝ)*t y) ∂μ) ≤
      (1-c)*growingDensityPinPartition μ W t u) (x : ℝ) :
    let Z := growingDensityPinPartition μ W t
    let p := growingDensityPinnedBetaWeight a (W-2+b) (fun u ↦ Z u/Z 0)
    let I := Ioo (0:ℝ) 1
    (∫ u in I ∩ {u | x < (W:ℝ)*u}, p u) / (∫ u in I, p u) ≤
      2*((a+1:ℕ):ℝ)*(a.factorial:ℝ)*(8/c)^(a+1)*Real.exp (-c*x/4) := by
  have hW₀ : 0 ≤ (W:ℝ) := Nat.cast_nonneg _
  have hW₁ : 1 ≤ (W:ℝ) := by exact_mod_cast (show 1 ≤ W from by omega)
  have hSmall : ((W-2+b:ℕ):ℝ) ≤ (W:ℝ) := by exact_mod_cast (show W-2+b ≤ W from by omega)
  have hGap : c*(W:ℝ)/2 ≤ ((W-2+b:ℕ):ℝ)-(W:ℝ)*(1-c) := by
    rw [Nat.cast_add, Nat.cast_sub hW]
    norm_num
    nlinarith only [hWidth, Nat.cast_nonneg (α:=ℝ) b]
  have hZ : Continuous (growingDensityPinPartition μ W t) := continuous_iff_continuousAt.mpr
    fun u ↦ (hasDerivAt_growingDensityPinPartition μ hW₀ hT ht htRange u).2.continuousAt
  exact growingDensityPinnedBeta_tail_fraction ((hZ.div_const _).measurable) hW₁ hc hSmall hGap
    (growingDensityPinPartition_ratio μ hW₀ hT ht htRange hMargin) x

end NHBandPoisson
