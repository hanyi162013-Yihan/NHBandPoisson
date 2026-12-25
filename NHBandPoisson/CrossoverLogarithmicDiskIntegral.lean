module

public import NHBandPoisson.CrossoverLogarithmicSpectrumCount
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The logarithmic weight in the pair calibration is integrable at
the pin, and locally bounded pair densities can be tested against it. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem logarithmicDiskWeight_superlevel {R t : ℝ} (hR : 0<R) (ht : 0<t) :
    {z : ℂ | t<logarithmicDiskWeight R z}=ball 0 (R*Real.exp (-t)) \ {0} := by
  let r := R*Real.exp (-t)
  have hrR : r≤R := by
    apply mul_le_of_le_one_right hR.le
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
  change {z : ℂ | t<logarithmicDiskWeight R z}=ball 0 r \ {0}
  ext z
  by_cases hz : z=0
  · subst z
    simp [logarithmicDiskWeight,ht.not_gt]
  have hz₀ : 0<‖z‖ := norm_pos_iff.mpr hz
  have hRewrite : t<Real.log (R*‖z‖⁻¹) ↔ ‖z‖<r := by
    rw [Real.lt_log_iff_exp_lt (mul_pos hR (inv_pos.mpr hz₀)),← div_eq_mul_inv,
      lt_div_iff₀ hz₀,mul_comm (Real.exp t),← lt_div_iff₀ (Real.exp_pos t)]
    unfold r
    rw [Real.exp_neg,div_eq_mul_inv]
  simp only [Set.mem_ofPred_eq,Set.mem_sdiff,mem_ball,dist_zero_right,mem_singleton_iff,hz,not_false_eq_true,
    and_true,logarithmicDiskWeight]
  by_cases hzR : ‖z‖≤R
  · rw [ite_eq_left hzR,hRewrite]
  · rw [ite_eq_right hzR]
    exact iff_of_false ht.not_gt (fun h ↦ hzR (h.le.trans hrR))

private theorem measure_logarithmicDiskWeight_superlevel {R t : ℝ} (hR : 0<R) (ht : 0<t) :
    volume {z : ℂ | t<logarithmicDiskWeight R z}=
      ENNReal.ofReal (Real.pi*R^2*Real.exp (-2*t)) := by
  let r := R*Real.exp (-t)
  have hr : 0<r := mul_pos hR (Real.exp_pos _)
  rw [logarithmicDiskWeight_superlevel hR ht,
    measure_sdiff_null' (measure_mono_null inter_subset_right (measure_singleton _)),
    Complex.volume_ball,mul_comm,← NNReal.coe_real_pi,← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_pow hr.le,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [NNReal.coe_real_pi]
  unfold r
  rw [mul_pow,← Real.exp_nat_mul]
  norm_num
  ring

private theorem lintegral_logarithmicDiskWeight {R : ℝ} (hR : 0<R) :
    (∫⁻ z : ℂ,ENNReal.ofReal (logarithmicDiskWeight R z))=ENNReal.ofReal (Real.pi*R^2/2) := by
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ (logarithmicDiskWeight_nonneg R))
    (measurable_logarithmicDiskWeight R).aemeasurable]
  have hE : IntegrableOn (fun t : ℝ ↦ Real.pi*R^2*Real.exp (-2*t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ)<0) 0).const_mul _
  calc
    _ = ∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal (Real.pi*R^2*Real.exp (-2*t)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact measure_logarithmicDiskWeight_superlevel hR ht
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hE (ae_of_all _ (fun _ ↦ by positivity)),
        integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0)]
      congr 1
      simp [div_eq_mul_inv]

theorem integrable_logarithmicDiskWeight {R : ℝ} (hR : 0<R) :
    Integrable (logarithmicDiskWeight R) (volume : Measure ℂ) := by
  apply (lintegral_ofReal_ne_top_iff_integrable (measurable_logarithmicDiskWeight R).aestronglyMeasurable
    (ae_of_all _ (logarithmicDiskWeight_nonneg R))).mp
  rw [lintegral_logarithmicDiskWeight hR]
  exact ENNReal.ofReal_ne_top

theorem integral_logarithmicDiskWeight {R : ℝ} (hR : 0<R) :
    (∫ z : ℂ,logarithmicDiskWeight R z)=Real.pi*R^2/2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (logarithmicDiskWeight_nonneg R))
    (measurable_logarithmicDiskWeight R).aestronglyMeasurable,lintegral_logarithmicDiskWeight hR,
    ENNReal.toReal_ofReal (by positivity)]

theorem tendsto_logarithmicDiskWeight_integral_of_locally_bounded
    {ι : Type*} {f : Filter ι} [f.IsCountablyGenerated]
    {R M : ℝ} (hR : 0<R) (p : ι→ℂ→ℝ) (q : ℂ→ℝ)
    (hp : ∀ᶠ i in f,Measurable (p i))
    (hBound : ∀ᶠ i in f,∀ z∈closedBall (0:ℂ) R,‖p i z‖≤M)
    (hPointwise : ∀ z∈closedBall (0:ℂ) R,Tendsto (fun i ↦ p i z) f (𝓝 (q z))) :
    Tendsto (fun i ↦ ∫ z : ℂ,logarithmicDiskWeight R z*p i z) f
      (𝓝 (∫ z : ℂ,logarithmicDiskWeight R z*q z)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ M*logarithmicDiskWeight R z) ?_ ?_
    ((integrable_logarithmicDiskWeight hR).const_mul M) ?_
  · filter_upwards [hp] with i hi
    exact ((measurable_logarithmicDiskWeight R).mul hi).aestronglyMeasurable
  · filter_upwards [hBound] with i hi
    apply ae_of_all
    intro z
    by_cases hz : z∈closedBall (0:ℂ) R
    · rw [norm_mul,Real.norm_of_nonneg (logarithmicDiskWeight_nonneg _ _),mul_comm M]
      exact mul_le_mul_of_nonneg_left (hi z hz) (logarithmicDiskWeight_nonneg _ _)
    · have hZ : logarithmicDiskWeight R z=0 := by
        unfold logarithmicDiskWeight
        exact ite_eq_right (by simpa only [mem_closedBall,dist_zero_right] using hz)
      simp [hZ]
  · apply ae_of_all
    intro z
    by_cases hz : z∈closedBall (0:ℂ) R
    · exact (hPointwise z hz).const_mul _
    · have hZ : logarithmicDiskWeight R z=0 := by
        unfold logarithmicDiskWeight
        exact ite_eq_right (by simpa only [mem_closedBall,dist_zero_right] using hz)
      simpa only [hZ,zero_mul] using
        (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (0:ℝ)) f (𝓝 0))

end NHBandPoisson
