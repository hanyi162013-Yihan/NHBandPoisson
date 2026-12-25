module

public import NHBandPoisson.ComplexCircleDerivativeBound
public import NHBandPoisson.DiskRadialMeans
public import NHBandPoisson.CompanionDirectionalIntegral

/-! The circular derivative estimate integrated over an annulus. -/

@[expose] public section

open MeasureTheory Metric Set Real
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_add_center_ball {F : ℂ → ℝ≥0∞} (hF : Measurable F)
    (c : ℂ) (R : ℝ) :
    (∫⁻ x in ball 0 R, F (x+c))=∫⁻ z in ball c R, F z := by
  let G := (ball c R).indicator F
  have hG : Measurable G := hF.indicator measurableSet_ball
  rw [← lintegral_indicator measurableSet_ball,← lintegral_indicator measurableSet_ball]
  rw [← (measurePreserving_add_right (volume : Measure ℂ) c).lintegral_comp hG]
  apply lintegral_congr
  intro x
  have he : x+c∈ball c R ↔ x∈ball (0:ℂ) R := by
    rw [mem_ball,mem_ball,dist_eq_norm,add_sub_cancel_right,dist_zero_right]
  by_cases hx : x∈ball (0:ℂ) R
  · rw [indicator_of_mem hx]
    exact (indicator_of_mem (he.mpr hx) _).symm
  · rw [indicator_of_notMem hx]
    exact (indicator_of_notMem (mt he.mp hx) _).symm

set_option maxHeartbeats 1200000 in
theorem ofReal_norm_deriv_mul_le_lintegral_abs_re {f : ℂ → ℂ} (hf : Measurable f)
    {c : ℂ} {R : ℝ} (hR : 0<R) (hA : DifferentiableOn ℂ f (closedBall c R)) :
    ENNReal.ofReal ((9*π*R^3/64)*‖deriv f c‖) ≤
      ∫⁻ z in ball c R, ENNReal.ofReal |(f z).re| := by
  let G (z : ℂ) := |(f z).re|
  let g (z : ℂ) := G (z+c)
  let a := 3*R/4
  let B := (a/2)*‖deriv f c‖
  have ha : 0≤a := by unfold a; positivity
  have haR : a≤R := by unfold a; linarith
  have hGa : ContinuousOn G (closedBall c R) :=
    (Complex.continuous_re.comp_continuousOn hA.continuousOn).abs
  have hRe : Measurable (fun z ↦ (f z).re) := Complex.continuous_re.measurable.comp hf
  have hG : Measurable G := by simpa only [G,Real.norm_eq_abs] using hRe.norm
  have hg : Measurable g := hG.comp (continuous_id.add continuous_const).measurable
  have hInt (r : ℝ) (hr : r∈Ioo a R) : CircleIntegrable g 0 r := by
    have hr0 : 0<r := ha.trans_lt hr.1
    apply ContinuousOn.circleIntegrable'
    refine hGa.comp (continuous_id.add continuous_const).continuousOn ?_
    intro z hz
    have hZ : ‖z‖ = r := by simpa only [mem_sphere,dist_zero_right,abs_of_pos hr0] using hz
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right,hZ]
    exact hr.2.le
  have hAvg (r : ℝ) (hr : r∈Ioo a R) : B≤circleAverage g 0 r := by
    have hr0 : 0<r := ha.trans_lt hr.1
    have hh := norm_deriv_le_circleAverage_abs_re hr0 (hA.mono (closedBall_subset_closedBall hr.2.le))
    change ‖deriv f c‖≤(2/r)*circleAverage G c r at hh
    rw [← circleAverage_map_add_const] at hh
    have he : (r/2)*(2/r)=1 := by field_simp
    have hB : (r/2)*‖deriv f c‖≤circleAverage g 0 r := by
      have hM := mul_le_mul_of_nonneg_left hh (by positivity : 0≤r/2)
      rwa [← mul_assoc,he,one_mul] at hM
    exact (mul_le_mul_of_nonneg_right (by linarith [hr.1]) (norm_nonneg _)).trans hB
  calc
    _ = ENNReal.ofReal (a*(2*π)*B*(R-a)) := by
      congr 1
      unfold a B
      ring
    _ ≤ ∫⁻ z in {z : ℂ | ‖z‖∈Ioo a R}, ENNReal.ofReal (g z) :=
      ofReal_mul_le_lintegral_annulus_of_circleAverage_le hg (fun _ ↦ abs_nonneg _) ha haR
        (by unfold B; positivity) hInt hAvg
    _ ≤ ∫⁻ z in ball (0:ℂ) R, ENNReal.ofReal (g z) := by
      refine lintegral_mono' (Measure.restrict_mono ?_ le_rfl) le_rfl
      intro z hz
      have hN : ‖z‖<R := hz.2
      rwa [mem_ball,dist_zero_right]
    _ = _ := lintegral_add_center_ball hG.ennreal_ofReal c R

end NHBandPoisson
