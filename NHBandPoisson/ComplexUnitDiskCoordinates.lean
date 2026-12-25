module

public import NHBandPoisson.GaussianProjectiveChart

/-! Separate the total squared length from one normalized complex
coordinate of a vector. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_complexVolume_sqrt_smul {h : ℝ} (hh : 0<h) {F : ℂ → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ w : ℂ, ENNReal.ofReal h*F (Real.sqrt h • w))=∫⁻ z : ℂ, F z := by
  have hs : 0<Real.sqrt h := Real.sqrt_pos.mpr hh
  have hM : Measurable (fun w : ℂ ↦ Real.sqrt h • w) := measurable_const_smul _
  have hFC : Measurable (fun w : ℂ ↦ F (Real.sqrt h • w)) := hF.comp hM
  rw [lintegral_const_mul _ hFC,← lintegral_map hF hM,
    map_addHaar_smul volume hs.ne',Complex.finrank_real_complex,Real.sq_sqrt hh.le,abs_inv,
    abs_of_pos hh,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
    ENNReal.ofReal_inv_of_pos hh,ENNReal.mul_inv_cancel (by simpa using hh) ENNReal.ofReal_ne_top,one_mul]

theorem lintegral_complexMass_to_disk {K : ℂ × ℝ → ℝ≥0∞} (hK : Measurable K) :
    (∫⁻ z : ℂ, ∫⁻ s in Ioi (0:ℝ), K (z,s))=
      ∫⁻ h in Ioi (0:ℝ), ∫⁻ w : ℂ,
        ENNReal.ofReal h*(Metric.ball (0:ℂ) 1).indicator
          (fun v : ℂ ↦ K (Real.sqrt h • v,h*(1-‖v‖^2))) w := by
  let F (p : ℂ × ℝ) :=
    {q : ℂ × ℝ | ‖q.1‖^2<q.2}.indicator (fun q ↦ K (q.1,q.2-‖q.1‖^2)) p
  have hF : Measurable F := by
    apply Measurable.indicator (hK.comp (by fun_prop))
    exact measurableSet_lt (by fun_prop) measurable_snd
  have hShift (z : ℂ) : (∫⁻ s in Ioi (0:ℝ), K (z,s))=∫⁻ h : ℝ, F (z,h) := by
    have hMz : Measurable (fun h : ℝ ↦ F (z,h)) := hF.comp (measurable_const.prodMk measurable_id)
    rw [← (measurePreserving_add_right (volume : Measure ℝ) (‖z‖^2)).lintegral_comp hMz,
      ← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro s
    change (Ioi (0:ℝ)).indicator (fun s ↦ K (z,s)) s=F (z,s+‖z‖^2)
    by_cases hs : 0<s
    · simp [F,Set.indicator_of_mem (show s∈Ioi (0:ℝ) from hs),show ‖z‖^2<s+‖z‖^2 by linarith]
    · simp [F,Set.indicator_of_notMem (show s∉Ioi (0:ℝ) from hs),show ¬ ‖z‖^2<s+‖z‖^2 by linarith]
  have hSwap : (∫⁻ z : ℂ, ∫⁻ h : ℝ, F (z,h))=∫⁻ h : ℝ, ∫⁻ z : ℂ, F (z,h) := by
    rw [← lintegral_prod _ hF.aemeasurable,lintegral_prod_symm _ hF.aemeasurable]
  have hRestr : (∫⁻ h : ℝ, ∫⁻ z : ℂ, F (z,h))=∫⁻ h in Ioi (0:ℝ), ∫⁻ z : ℂ, F (z,h) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro h
    by_cases hh : 0<h
    · rw [indicator_of_mem (show h∈Ioi (0:ℝ) from hh)]
    · rw [indicator_of_notMem (show h∉Ioi (0:ℝ) from hh)]
      calc
        _ = ∫⁻ _ : ℂ, 0 := lintegral_congr fun z ↦ by
          have hn : (z,h)∉{q : ℂ × ℝ | ‖q.1‖^2<q.2} := by
            change ¬ ‖z‖^2<h
            linarith [sq_nonneg ‖z‖]
          exact indicator_of_notMem hn _
        _ = _ := lintegral_zero
  simp_rw [hShift]
  rw [hSwap,hRestr]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with h hh
  change 0<h at hh
  have hMh : Measurable (fun z : ℂ ↦ F (z,h)) := hF.comp (measurable_id.prodMk measurable_const)
  rw [← lintegral_complexVolume_sqrt_smul hh hMh]
  apply lintegral_congr
  intro w
  congr 1
  have hSq : ‖Real.sqrt h • w‖^2=h*‖w‖^2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg h),mul_pow,Real.sq_sqrt hh.le]
  have hMem : ‖Real.sqrt h • w‖^2<h ↔ w∈Metric.ball (0:ℂ) 1 := by
    rw [hSq,Metric.mem_ball,dist_zero_right]
    have hAux : h*‖w‖^2<h ↔ ‖w‖^2<(1:ℝ) := by
      simpa only [mul_one] using (mul_lt_mul_iff_right₀ hh : h*‖w‖^2<h*1 ↔ ‖w‖^2<1)
    exact hAux.trans (by simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg w) (by norm_num : (0:ℝ)≤1)))
  have hm' : (Real.sqrt h • w,h)∈{q : ℂ × ℝ | ‖q.1‖^2<q.2} ↔ w∈Metric.ball (0:ℂ) 1 := hMem
  unfold F
  by_cases hw : w∈Metric.ball (0:ℂ) 1
  · rw [indicator_of_mem hw,indicator_of_mem (hm'.mpr hw)]
    change K (Real.sqrt h • w,h-‖Real.sqrt h • w‖^2)=_
    rw [hSq,mul_sub,mul_one]
  · rw [indicator_of_notMem hw,indicator_of_notMem (mt hm'.mp hw)]

end NHBandPoisson
