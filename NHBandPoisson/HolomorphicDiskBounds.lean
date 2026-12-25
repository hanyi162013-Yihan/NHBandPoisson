module

public import NHBandPoisson.HolomorphicCircleBounds
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! Integrating the Cauchy estimates over an annulus gives bounds in
terms of a planar average on the disk. -/

@[expose] public section

open MeasureTheory Metric Set Real
open scoped ENNReal

namespace NHBandPoisson

theorem polarCoord_symm_eq_circleMap (r t : ℝ) :
    Complex.polarCoord.symm (r,t)=circleMap 0 r t := by
  rw [Complex.polarCoord_symm_apply,circleMap_zero,Complex.exp_mul_I]
  simp

theorem integral_circleMap_Ioo (g : ℂ → ℝ) (r : ℝ) :
    (∫ t in Ioo (-π) π, g (circleMap 0 r t))=2*π*circleAverage g 0 r := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hper : Function.Periodic (fun t ↦ g (circleMap 0 r t)) (2*π) :=
    (periodic_circleMap 0 r).comp g
  have hshift := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π+2*π=π by ring,zero_add] at hshift
  rw [hshift,circleAverage_def,smul_eq_mul]
  field_simp [Real.pi_ne_zero]

private theorem integral_annulus_eq_polar (g : ℂ → ℝ) {a R : ℝ} (ha : 0≤a) :
    (∫ w in {w : ℂ | ‖w‖∈Ioo a R}, g w)=
      ∫ p in Ioo a R ×ˢ Ioo (-π) π, p.1*g (Complex.polarCoord.symm p) := by
  let S := {w : ℂ | ‖w‖∈Ioo a R}
  let A := Ioo a R ×ˢ Ioo (-π) π
  have hS : MeasurableSet S := (measurableSet_Ioo (a := a) (b := R)).preimage continuous_norm.measurable
  have hA : MeasurableSet A := measurableSet_Ioo.prod measurableSet_Ioo
  have hP : MeasurableSet Complex.polarCoord.target := Complex.polarCoord.open_target.measurableSet
  rw [← integral_indicator hS,← Complex.integral_comp_polarCoord_symm (S.indicator g)]
  change (∫ p in Complex.polarCoord.target, p.1 • (S.indicator g) (Complex.polarCoord.symm p))=
    ∫ p in A, p.1*g (Complex.polarCoord.symm p)
  rw [← integral_indicator hP,← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [] with p
  by_cases hp : p∈Complex.polarCoord.target
  · have hR : 0<p.1 := (mem_prod.mp (Complex.polarCoord_target ▸ hp)).1
    have hw : ‖Complex.polarCoord.symm p‖=p.1 := by
      rw [Complex.norm_polarCoord_symm,abs_of_pos hR]
    have he : Complex.polarCoord.symm p∈S ↔ p∈A := by
      change (‖Complex.polarCoord.symm p‖∈Ioo a R) ↔ (p.1∈Ioo a R ∧ p.2∈Ioo (-π) π)
      rw [hw]
      simp [((mem_prod.mp (Complex.polarCoord_target ▸ hp)).2)]
    by_cases hpa : p∈A
    · simp only [indicator_of_mem hp,indicator_of_mem hpa,indicator_of_mem (he.mpr hpa),smul_eq_mul]
    · simp only [indicator_of_mem hp,indicator_of_notMem hpa,indicator_of_notMem (mt he.mp hpa),smul_zero]
  · have hpa : p∉A := by
      intro hpa
      apply hp
      rw [Complex.polarCoord_target]
      exact ⟨ha.trans_lt (mem_prod.mp hpa).1.1,(mem_prod.mp hpa).2⟩
    rw [indicator_of_notMem hp,indicator_of_notMem hpa]

set_option maxHeartbeats 650000 in
theorem mul_le_integral_disk_of_circleAverage_le {g : ℂ → ℝ} (hg : Continuous g)
    (hg₀ : ∀ w, 0≤g w) {R B : ℝ} (hR : 0<R) (hB : 0≤B)
    (hAvg : ∀ r∈Ioo (3*R/4) R, B≤circleAverage g 0 r) :
    (3*π*R^2/8)*B≤∫ w in ball (0:ℂ) R, g w := by
  let a := 3*R/4
  let U := Ioo a R
  let V := Ioo (-π) π
  let Q (p : ℝ × ℝ) := p.1*g (Complex.polarCoord.symm p)
  have ha : 0≤a := by unfold a; positivity
  have haR : a≤R := by unfold a; linarith
  have hBall : IntegrableOn g (ball (0:ℂ) R) :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hQcont : Continuous Q := by
    unfold Q
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hQ : IntegrableOn Q (U ×ˢ V) (volume : Measure (ℝ × ℝ)) :=
    (hQcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod] at hQ
  have hF : IntegrableOn (fun r ↦ ∫ t in V, Q (r,t)) U := by
    rw [IntegrableOn,← Measure.prod_restrict] at hQ
    exact hQ.integral_prod_left
  have hMono (r : ℝ) (hr : r∈U) : a*(2*π)*B≤∫ t in V, Q (r,t) := by
    unfold Q V
    simp_rw [polarCoord_symm_eq_circleMap]
    rw [integral_const_mul,integral_circleMap_Ioo]
    have hr' : a≤r := hr.1.le
    have hE : 0≤2*π*B := by positivity
    calc
      _ = a*(2*π*B) := by ring
      _ ≤ r*(2*π*B) := mul_le_mul_of_nonneg_right hr' hE
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hAvg r hr) (by positivity)) (ha.trans hr')
  have hArea : (volume : Measure ℝ).real U=R-a := by
    rw [measureReal_def,show U=Ioo a R from rfl,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr haR)]
  have hUfinite : (volume : Measure ℝ) U≠∞ := by simp [U,Real.volume_Ioo]
  have hLower := setIntegral_ge_of_const_le_real (μ := (volume : Measure ℝ))
    (measurableSet_Ioo (a := a) (b := R)) hUfinite hMono hF
  rw [hArea] at hLower
  calc
    _ = a*(2*π)*B*(R-a) := by unfold a; ring
    _ ≤ ∫ r in U, ∫ t in V, Q (r,t) := hLower
    _ = ∫ w in {w : ℂ | ‖w‖∈Ioo a R}, g w := by
      rw [integral_annulus_eq_polar g ha,Measure.volume_eq_prod,setIntegral_prod _ hQ]
    _ ≤ _ := setIntegral_mono_set hBall (ae_of_all _ hg₀)
      (ae_of_all _ (fun w hw ↦ by simpa [mem_ball,dist_zero_right] using hw.2))

theorem holomorphic_sq_variation_le_diskIntegral {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {R : ℝ} (hR : 0<R) {ζ : ℂ} (hζ : ‖ζ‖≤R/2) :
    let H := (∫ w in ball (0:ℂ) R, ‖f w‖^2)/(3*π*R^2/8)
    ‖f 0‖^2≤H ∧ ‖f ζ‖^2≤9*H ∧ |‖f ζ‖^2-‖f 0‖^2|≤16*(‖ζ‖/R)*H := by
  let g (w : ℂ) := ‖f w‖^2
  let A := 3*π*R^2/8
  let H := (∫ w in ball (0:ℂ) R, g w)/A
  have hA : 0<A := by unfold A; positivity
  have hg : Continuous g := hf.continuous.norm.pow 2
  have hg₀ (w : ℂ) : 0≤g w := sq_nonneg _
  have hB (B : ℝ) (hB₀ : 0≤B) (havg : ∀ r∈Ioo (3*R/4) R, B≤circleAverage g 0 r) : B≤H :=
    (le_div_iff₀ hA).mpr (by rw [mul_comm]; exact mul_le_integral_disk_of_circleAverage_le hg hg₀ hR hB₀ havg)
  change g 0≤H ∧ g ζ≤9*H ∧ |g ζ-g 0|≤16*(‖ζ‖/R)*H
  refine ⟨hB (g 0) (hg₀ _) (fun r hr ↦ (holomorphic_sq_variation_le_circleAverage hf hR hr.1.le hζ).1),?_,?_⟩
  · have hh := hB (g ζ/9) (by positivity) fun r hr ↦
      (div_le_iff₀ (by norm_num : (0:ℝ)<9)).mpr (by
        rw [mul_comm]
        exact (holomorphic_sq_variation_le_circleAverage hf hR hr.1.le hζ).2.1)
    linarith
  · by_cases h : ζ=0
    · simp [h,g]
    have hc : 0<16*(‖ζ‖/R) := by
      have := norm_pos_iff.mpr h
      positivity
    have hh := hB (|g ζ-g 0|/(16*(‖ζ‖/R))) (by positivity) fun r hr ↦
      (div_le_iff₀ hc).mpr (by
        rw [mul_comm]
        exact (holomorphic_sq_variation_le_circleAverage hf hR hr.1.le hζ).2.2)
    exact ((div_le_iff₀ hc).mp hh).trans_eq (mul_comm _ _)

end NHBandPoisson
