module

public import NHBandPoisson.PoissonSegmentSwitchVoid

/-! Adjacent void events share an endpoint winner. Their joint
probability has a Gaussian deficit relative to independence. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

def adjacentVoidEvent (r : ℝ) : Set State :=
  {p | segmentNearestSwitchInteger 0 (r : ℂ) p = 0 ∧
    segmentNearestSwitchInteger (r : ℂ) ((2*r : ℝ) : ℂ) p = 0}

theorem ae_adjacentVoidEvent_iff {r : ℝ} :
    ∀ᵐ p ∂law, p ∈ adjacentVoidEvent r ↔
      segmentNearestSwitchInteger 0 ((2*r : ℝ) : ℂ) p = 0 := by
  let a : ℂ := 0
  let b : ℂ := r
  let c : ℂ := (2*r : ℝ)
  have hMid : a+((1/2 : ℝ) : ℂ)*(c-a) = b := by
    simp [a,b,c,Complex.ofReal_mul]
  filter_upwards [ae_segmentNearestSwitchInteger_eq_zero_iff a b,
    ae_segmentNearestSwitchInteger_eq_zero_iff b c,
    ae_segmentNearestSwitchInteger_eq_zero_iff a c,
    ae_nearestAtomAt_segment_of_eq_endpoints a c (t := 1/2) (by norm_num : 1/2 ∈ Icc (0:ℝ) 1)]
    with p hab hbc hac hmid
  change (segmentNearestSwitchInteger a b p = 0 ∧ segmentNearestSwitchInteger b c p = 0) ↔ _
  rw [hab,hbc,hac]
  rw [hMid] at hmid
  constructor
  · exact fun ⟨h₀,h₁⟩ ↦ h₀.trans h₁
  · exact fun h ↦ ⟨(hmid h).symm,(hmid h).trans h⟩

theorem real_adjacentVoidEvent {r : ℝ} (hr : 0 ≤ r) :
    law.real (adjacentVoidEvent r) = nearestAtomDistanceProbability (2*r) := by
  have he : law (adjacentVoidEvent r) =
      law {p | segmentNearestSwitchInteger 0 ((2*r : ℝ) : ℂ) p = 0} :=
    measure_congr ((ae_adjacentVoidEvent_iff (r := r)).mono fun _ h ↦ eq_iff_iff.mpr h)
  rw [measureReal_def,he,← measureReal_def,real_segmentNearestSwitchInteger_zero,
    dist_zero_left,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

theorem real_adjacentVoidEvent_right {r : ℝ} (hr : 0 ≤ r) :
    law.real {p | segmentNearestSwitchInteger (r : ℂ) ((2*r : ℝ) : ℂ) p = 0} =
      nearestAtomDistanceProbability r := by
  rw [real_segmentNearestSwitchInteger_zero,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,
    show r-2*r = -r by ring, norm_neg, Real.norm_of_nonneg hr]

theorem tendsto_scaled_adjacentVoid_ratio :
    Tendsto (fun r : ℝ ↦ Real.exp (Real.pi*r^2) *
      (law.real (adjacentVoidEvent r) / nearestAtomDistanceProbability r ^ 2)) atTop (𝓝 2) := by
  let p := nearestAtomDistanceProbability
  let f (r : ℝ) := Real.exp (Real.pi*r^2/2)*p r
  have hF : Tendsto f atTop (𝓝 (1/2)) := tendsto_exp_pi_mul_sq_half_mul_nearestAtomDistanceProbability
  have hScale : Tendsto (fun r : ℝ ↦ 2*r) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have hConv : Tendsto (fun r ↦ f (2*r) / (f r)^2) atTop (𝓝 2) := by
    have h := (hF.comp hScale).div (hF.pow 2) (by norm_num)
    norm_num at h
    exact h
  refine hConv.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  rw [real_adjacentVoidEvent hr]
  change (Real.exp (Real.pi*(2*r)^2/2)*p (2*r))/(Real.exp (Real.pi*r^2/2)*p r)^2 =
    Real.exp (Real.pi*r^2)*(p (2*r)/(p r)^2)
  have hD : (Real.exp (Real.pi*r^2/2)*p r)^2 = Real.exp (2*(Real.pi*r^2/2))*(p r)^2 := by
    rw [mul_pow,pow_two (Real.exp _),← Real.exp_add,← two_mul]
  rw [hD]
  have hE : Real.pi*(2*r)^2/2 = (2:ℝ)*(Real.pi*r^2/2)+Real.pi*r^2 := by ring
  rw [hE,Real.exp_add]
  field_simp [(Real.exp_pos _).ne',(nearestAtomDistanceProbability_pos r).ne']

theorem tendsto_adjacentVoid_ratio :
    Tendsto (fun r : ℝ ↦ law.real (adjacentVoidEvent r)/nearestAtomDistanceProbability r^2) atTop (𝓝 0) := by
  have hExp : Tendsto (fun r : ℝ ↦ Real.exp (-(Real.pi*r^2))) atTop (𝓝 0) := by
    have hSq : Tendsto (fun r : ℝ ↦ r^2) atTop atTop := tendsto_pow_atTop (by decide)
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hSq.const_mul_atTop Real.pi_pos)
  have h := hExp.mul tendsto_scaled_adjacentVoid_ratio
  rw [zero_mul] at h
  refine h.congr fun r ↦ ?_
  rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

theorem eventually_real_adjacentVoidEvent_lt_independent :
    ∀ᶠ r : ℝ in atTop,
      law.real (adjacentVoidEvent r) <
        law.real {p | segmentNearestSwitchInteger 0 (r : ℂ) p = 0} *
        law.real {p | segmentNearestSwitchInteger (r : ℂ) ((2*r : ℝ) : ℂ) p = 0} := by
  filter_upwards [(tendsto_order.mp tendsto_adjacentVoid_ratio).2 1 zero_lt_one,eventually_ge_atTop (0:ℝ)]
    with r hRatio hr
  rw [real_segmentNearestSwitchInteger_zero,dist_zero_left,Complex.norm_real,Real.norm_of_nonneg hr,
    real_adjacentVoidEvent_right hr,← pow_two]
  simpa only [one_mul] using (div_lt_iff₀ (pow_pos (nearestAtomDistanceProbability_pos r) 2)).mp hRatio

end NHBandPoisson.PlanarPoissonSample
