module

public import PeriodicBands.WeakTailMoment

/-! # A quantitative first-moment budget from a quadratic probability tail -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

theorem quadratic_tail_integrable_mean_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    {C : ℝ} (hC : 0 ≤ C)
    (hTail : ∀ t : ℝ, 1 ≤ t → μ.real {x | t ≤ f x} ≤ C * t ^ (-2 : ℝ)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ 1 + C := by
  have hTailENN (t : ℝ) (ht : 1 ≤ t) : μ {x | t ≤ f x} ≤ ENNReal.ofReal (C * t ^ (-2 : ℝ)) := by
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
    exact hTail t ht
  have hFinite := fractional_moment_of_real_polynomial_tail μ f hf hf0
    (a := 2) (b := 1) (by norm_num) (by norm_num) hC hTailENN
  simp only [Real.rpow_one] at hFinite
  have hInt : Integrable f μ := (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
    (ae_of_all _ hf0)).mp hFinite.ne
  have hNear : IntegrableOn (fun _t : ℝ => (1 : ℝ)) (Ioo 0 1) := by
    have h : IntegrableOn (fun t : ℝ => t ^ (0 : ℝ)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
    simpa only [Real.rpow_zero] using h
  have hFar : IntegrableOn (fun t : ℝ => C * t ^ (-2 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul C
  let g := fun t : ℝ => (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t +
    (Ioi (1 : ℝ)).indicator (fun t => C * t ^ (-2 : ℝ)) t
  have hNearI := hNear.integrable_indicator measurableSet_Ioo
  have hFarI := hFar.integrable_indicator measurableSet_Ioi
  have hg : Integrable g (volume : Measure ℝ) := hNearI.add hFarI
  let T := fun t : ℝ => μ.real {x | t ≤ f x}
  have hTMeas : Measurable T := Antitone.measurable (fun s t hst =>
    measureReal_mono (h₂ := measure_ne_top _ _) (by intro x hx; exact hst.trans hx))
  have hDom : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), T t ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) 1)] with t ht ht1
    change 0 < t at ht
    by_cases htNear : t < 1
    · have hN : t ∈ Ioo (0 : ℝ) 1 := ⟨ht, htNear⟩
      have hF : t ∉ Ioi (1 : ℝ) := by simp only [mem_Ioi]; linarith
      dsimp only [g]
      rw [indicator_of_mem hN, indicator_of_notMem hF, add_zero]
      exact measureReal_le_one
    · have htFar : 1 < t := lt_of_le_of_ne (le_of_not_gt htNear) (Ne.symm ht1)
      have hN : t ∉ Ioo (0 : ℝ) 1 := by simp [htNear]
      have hF : t ∈ Ioi (1 : ℝ) := htFar
      dsimp only [g]
      rw [indicator_of_notMem hN, indicator_of_mem hF, zero_add]
      exact hTail t htFar.le
  have hTI : Integrable T (volume.restrict (Ioi (0 : ℝ))) := by
    apply hg.restrict.mono' hTMeas.aestronglyMeasurable
    filter_upwards [hDom] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (measureReal_nonneg : 0 ≤ T t)]
    exact ht
  have hSupp : ∀ t : ℝ, t ∉ Ioi (0 : ℝ) → g t = 0 := by
    intro t ht
    have hN : t ∉ Ioo (0 : ℝ) 1 := by intro h; exact ht h.1
    have hF : t ∉ Ioi (1 : ℝ) := by simp only [mem_Ioi] at ht ⊢; linarith
    simp only [g, indicator_of_notMem hN, indicator_of_notMem hF, add_zero]
  have hValue : (∫ t, g t) = 1 + C := by
    dsimp only [g]
    rw [integral_add hNearI hFarI, integral_indicator measurableSet_Ioo,
      integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
    norm_num
  refine ⟨hInt, ?_⟩
  calc
    _ = ∫ t in Ioi (0 : ℝ), T t := hInt.integral_eq_integral_meas_le (ae_of_all _ hf0)
    _ ≤ ∫ t in Ioi (0 : ℝ), g t := integral_mono_ae hTI hg.restrict hDom
    _ = ∫ t, g t := setIntegral_eq_integral_of_forall_compl_eq_zero hSupp
    _ = 1 + C := hValue

end PeriodicBands
