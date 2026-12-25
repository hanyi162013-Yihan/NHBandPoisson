module

public import NHBandPoisson.HolomorphicDiskBounds

/-! Nonnegative measurable functions can be compared with their radial
circle averages without requiring integrability before the comparison. -/

@[expose] public section

open MeasureTheory Metric Set Real
open scoped ENNReal

namespace NHBandPoisson

private theorem lintegral_annulus_eq_polar (g : ℂ → ℝ≥0∞) {a R : ℝ} (ha : 0≤a) :
    (∫⁻ w in {w : ℂ | ‖w‖∈Ioo a R}, g w)=
      ∫⁻ p in Ioo a R ×ˢ Ioo (-π) π, ENNReal.ofReal p.1*g (Complex.polarCoord.symm p) := by
  let S := {w : ℂ | ‖w‖∈Ioo a R}
  let A := Ioo a R ×ˢ Ioo (-π) π
  have hS : MeasurableSet S := (measurableSet_Ioo (a := a) (b := R)).preimage continuous_norm.measurable
  have hA : MeasurableSet A := measurableSet_Ioo.prod measurableSet_Ioo
  have hP : MeasurableSet Complex.polarCoord.target := Complex.polarCoord.open_target.measurableSet
  rw [← lintegral_indicator hS,← Complex.lintegral_comp_polarCoord_symm (S.indicator g)]
  change (∫⁻ p in Complex.polarCoord.target, ENNReal.ofReal p.1 * (S.indicator g) (Complex.polarCoord.symm p))=
    ∫⁻ p in A, ENNReal.ofReal p.1*g (Complex.polarCoord.symm p)
  rw [← lintegral_indicator hP,← lintegral_indicator hA]
  apply lintegral_congr
  intro p
  by_cases hp : p∈Complex.polarCoord.target
  · have hR : 0<p.1 := (mem_prod.mp (Complex.polarCoord_target ▸ hp)).1
    have hw : ‖Complex.polarCoord.symm p‖=p.1 := by
      rw [Complex.norm_polarCoord_symm,abs_of_pos hR]
    have he : Complex.polarCoord.symm p∈S ↔ p∈A := by
      change (‖Complex.polarCoord.symm p‖∈Ioo a R) ↔ (p.1∈Ioo a R ∧ p.2∈Ioo (-π) π)
      rw [hw]
      simp [((mem_prod.mp (Complex.polarCoord_target ▸ hp)).2)]
    by_cases hpa : p∈A
    · simp only [indicator_of_mem hp,indicator_of_mem hpa,indicator_of_mem (he.mpr hpa)]
    · simp only [indicator_of_mem hp,indicator_of_notMem hpa,indicator_of_notMem (mt he.mp hpa),mul_zero]
  · have hpa : p∉A := by
      intro hpa
      apply hp
      rw [Complex.polarCoord_target]
      exact ⟨ha.trans_lt (mem_prod.mp hpa).1.1,(mem_prod.mp hpa).2⟩
    rw [indicator_of_notMem hp,indicator_of_notMem hpa]

set_option maxHeartbeats 1000000 in
theorem ofReal_mul_le_lintegral_annulus_of_circleAverage_le
    {g : ℂ → ℝ} (hg : Measurable g) (hg₀ : ∀ w, 0≤g w)
    {a b B : ℝ} (ha : 0≤a) (hab : a≤b) (hB : 0≤B)
    (hInt : ∀ r∈Ioo a b, CircleIntegrable g 0 r)
    (hAvg : ∀ r∈Ioo a b, B≤circleAverage g 0 r) :
    ENNReal.ofReal (a*(2*π)*B*(b-a))≤∫⁻ w in {w : ℂ | ‖w‖∈Ioo a b}, ENNReal.ofReal (g w) := by
  let U := Ioo a b
  let V := Ioo (-π) π
  let ν := (volume : Measure ℝ).restrict V
  let μ := (volume : Measure ℝ).restrict U
  let Q (p : ℝ × ℝ) := ENNReal.ofReal p.1 * ENNReal.ofReal (g (Complex.polarCoord.symm p))
  have hPc : Continuous Complex.polarCoord.symm := by
    have he : Complex.polarCoord.symm = fun p : ℝ × ℝ ↦
        (p.1:ℂ)*(Complex.ofReal (Real.cos p.2)+Complex.ofReal (Real.sin p.2)*Complex.I) :=
      funext Complex.polarCoord_symm_apply
    rw [he]
    fun_prop
  have hG : Measurable (fun p : ℝ × ℝ ↦ g (Complex.polarCoord.symm p)) := hg.comp hPc.measurable
  have hQ : Measurable Q := measurable_fst.ennreal_ofReal.mul hG.ennreal_ofReal
  rw [lintegral_annulus_eq_polar (fun w ↦ ENNReal.ofReal (g w)) ha]
  change _≤∫⁻ p in U ×ˢ V, Q p
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,lintegral_prod _ hQ.aemeasurable]
  have hν (r : ℝ) (hr : r∈U) : Integrable (fun t ↦ g (circleMap 0 r t)) ν := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])).mp
    have hper : Function.Periodic (fun t ↦ g (circleMap 0 r t)) (2*π) :=
      (periodic_circleMap 0 r).comp g
    have hπ : 0<2*π := by positivity
    exact hper.intervalIntegrable₀ hπ.ne' (hInt r hr) _ _
  have hMono (r : ℝ) (hr : r∈U) : ENNReal.ofReal (a*(2*π)*B)≤∫⁻ t, Q (r,t) ∂ν := by
    have hmr : Measurable (fun t ↦ ENNReal.ofReal (g (Complex.polarCoord.symm (r,t)))) :=
      hG.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)
    change _≤∫⁻ t, ENNReal.ofReal r*ENNReal.ofReal (g (Complex.polarCoord.symm (r,t))) ∂ν
    rw [lintegral_const_mul _ hmr]
    simp_rw [polarCoord_symm_eq_circleMap]
    rw [← ofReal_integral_eq_lintegral_ofReal (hν r hr) (ae_of_all _ fun _ ↦ hg₀ _),
      integral_circleMap_Ioo,← ENNReal.ofReal_mul (ha.trans hr.1.le)]
    apply ENNReal.ofReal_le_ofReal
    have hC := mul_le_mul_of_nonneg_left (hAvg r hr) (show 0≤2*π by positivity)
    calc
      _ = a*(2*π*B) := by ring
      _ ≤ r*(2*π*B) := mul_le_mul_of_nonneg_right hr.1.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hC (ha.trans hr.1.le)
  have hAe : ∀ᵐ r ∂μ, ENNReal.ofReal (a*(2*π)*B)≤∫⁻ t, Q (r,t) ∂ν := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := a) (b := b))] with r hr
    exact hMono r hr
  refine le_trans ?_ (lintegral_mono_ae hAe)
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,← ENNReal.ofReal_mul (by positivity)]

end NHBandPoisson
