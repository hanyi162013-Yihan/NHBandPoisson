module

public import NHBandPoisson.CoupledDiskLaplace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! A disk-count bound transfers to sets whose boundary layer has small
expected count. The indicator of the set is averaged on small disks. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace NHBandPoisson

private theorem diskSmoothedTest_indicator_bounds (S : Set ℂ) (hS : MeasurableSet S)
    {r : ℝ} (hr : 0<r) (w : ℂ) :
    0≤diskSmoothedTest (S.indicator (fun _ ↦ (1:ℝ))) r w ∧
      diskSmoothedTest (S.indicator (fun _ ↦ (1:ℝ))) r w≤1 := by
  let f := S.indicator (fun _ : ℂ ↦ (1:ℝ))
  have h₀ (z : ℂ) : 0≤f z := by by_cases hz : z∈S <;> simp [f,hz]
  have h₁ (z : ℂ) : f z≤1 := by by_cases hz : z∈S <;> simp [f,hz]
  have hMeas : Measurable f := measurable_const.indicator hS
  have : IsFiniteMeasure ((volume : Measure ℂ).restrict (ball w r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi : IntegrableOn f (ball w r) :=
    (Integrable.of_bound (hMeas.aestronglyMeasurable (μ:=volume.restrict (ball w r))) 1
      (Eventually.of_forall (fun z ↦ by rw [Real.norm_of_nonneg (h₀ z)]; exact h₁ z)))
  have hVol : (volume : Measure ℂ).real (ball w r)=Real.pi*r^2 := by
    rw [Measure.real,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le,ENNReal.coe_toReal]
    exact mul_comm _ _
  change 0≤(Real.pi*r^2)⁻¹*(∫ z in ball w r,f z) ∧
    (Real.pi*r^2)⁻¹*(∫ z in ball w r,f z)≤1
  refine ⟨mul_nonneg (by positivity) (integral_nonneg h₀),?_⟩
  calc
    _≤(Real.pi*r^2)⁻¹*(∫ _z in ball w r,1) :=
      mul_le_mul_of_nonneg_left (integral_mono hi (integrableOn_const measure_ball_lt_top.ne) h₁) (by positivity)
    _=1 := by rw [setIntegral_const,smul_eq_mul,mul_one,hVol,inv_mul_cancel₀ (by positivity)]

theorem diskSmoothedTest_indicator_eq_of_constant (S : Set ℂ) {r : ℝ}
    (hr : 0<r) (w : ℂ) (h : ∀ z∈ball w r,z∈S ↔ w∈S) :
    diskSmoothedTest (S.indicator (fun _ ↦ (1:ℝ))) r w=S.indicator (fun _ ↦ 1) w := by
  let f := S.indicator (fun _ : ℂ ↦ (1:ℝ))
  have he : (∫ z in ball w r,f z)=∫ _z in ball w r,f w := by
    apply setIntegral_congr_fun measurableSet_ball
    intro z hz
    by_cases hw : w∈S
    · simp [f,hw,(h z hz).mpr hw]
    · simp [f,hw,(h z hz).not.mpr hw]
  have hVol : (volume : Measure ℂ).real (ball w r)=Real.pi*r^2 := by
    rw [Measure.real,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le,ENNReal.coe_toReal]
    exact mul_comm _ _
  change (Real.pi*r^2)⁻¹*(∫ z in ball w r,f z)=f w
  rw [he,setIntegral_const,smul_eq_mul,hVol,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

private theorem abs_sum_diskSmoothed_sub_le_layer {J : Type*} [Fintype J] (x : J → ℂ)
    (f g : ℂ → ℝ) (r : ℝ) (h : ∀ z,|f z-diskSmoothedTest f r z|≤g z) :
    |(∑ j,f (x j))-(∑ j,diskSmoothedTest f r (x j))|≤∑ j,g (x j) := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ h (x j))

set_option maxHeartbeats 1700000 in
theorem integral_abs_setCount_sub_le_of_diskComparison
    {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → I → ℂ} {Y : Ω → J → ℂ} (hX : Measurable X) (hY : Measurable Y)
    {S T : Set ℂ} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hVol : volume S≠∞) {r Δ : ℝ} (hr : 0<r)
    (hLayer : ∀ w∉T, ∀ z∈ball w r,z∈S ↔ w∈S)
    (hDiff : ∀ z∈S,(∫ p,|configurationDiskCount (X p) z r-configurationDiskCount (Y p) z r| ∂μ)≤Δ) :
    (∫ p,|(∑ i,S.indicator (fun _ ↦ (1:ℝ)) (X p i))-
      (∑ j,S.indicator (fun _ ↦ (1:ℝ)) (Y p j))| ∂μ)≤
      (∫ p,(∑ i,T.indicator (fun _ ↦ (1:ℝ)) (X p i))+
        (∑ j,T.indicator (fun _ ↦ (1:ℝ)) (Y p j)) ∂μ)+
      (Real.pi*r^2)⁻¹*((volume : Measure ℂ).real S*Δ) := by
  let f := S.indicator (fun _ : ℂ ↦ (1:ℝ))
  let g := T.indicator (fun _ : ℂ ↦ (1:ℝ))
  let k := (Real.pi*r^2)⁻¹
  have hk : 0≤k := by unfold k; positivity
  have hfM : Measurable f := measurable_const.indicator hS
  have hgM : Measurable g := measurable_const.indicator hT
  have hf : Integrable f := (integrableOn_const (C:=(1:ℝ)) hVol).integrable_indicator hS
  have hf₀ (z : ℂ) : 0≤f z := by by_cases hz : z∈S <;> simp [f,hz]
  have hf₁ (z : ℂ) : f z≤1 := by by_cases hz : z∈S <;> simp [f,hz]
  have hg₀ (z : ℂ) : 0≤g z := by by_cases hz : z∈T <;> simp [g,hz]
  have hg₁ (z : ℂ) : g z≤1 := by by_cases hz : z∈T <;> simp [g,hz]
  let D (p : Ω × ℂ) := |configurationDiskCount (X p.1) p.2 r-configurationDiskCount (Y p.1) p.2 r|
  let K (p : Ω × ℂ) := f p.2*D p
  have hD : Measurable D := continuous_abs.measurable.comp
    ((measurable_configurationDiskCount_joint X hX r).sub (measurable_configurationDiskCount_joint Y hY r))
  have hK : Measurable K := (hfM.comp measurable_snd).mul hD
  have hKi : Integrable K (μ.prod volume) := by
    apply (hf.mul_const ((Fintype.card I:ℝ)+(Fintype.card J:ℝ))).comp_snd μ
      |>.mono' hK.aestronglyMeasurable
    refine Eventually.of_forall fun p ↦ ?_
    change ‖K p‖≤f p.2*((Fintype.card I:ℝ)+(Fintype.card J:ℝ))
    rw [Real.norm_of_nonneg (mul_nonneg (hf₀ _) (abs_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ (hf₀ _)
    exact (abs_sub _ _).trans (add_le_add
      (by rw [abs_of_nonneg (configurationDiskCount_nonneg _ _ _)]; exact configurationDiskCount_le_card _ _ _)
      (by rw [abs_of_nonneg (configurationDiskCount_nonneg _ _ _)]; exact configurationDiskCount_le_card _ _ _))
  have hKbound : (∫ p,K p ∂μ.prod volume)≤(volume : Measure ℂ).real S*Δ := by
    rw [integral_prod_symm _ hKi,← integral_indicator_one hS,← integral_mul_const]
    apply integral_mono hKi.integral_prod_right (hf.mul_const _)
    intro z
    change (∫ p,f z*D (p,z) ∂μ)≤f z*Δ
    rw [integral_const_mul]
    by_cases hz : z∈S
    · exact mul_le_mul_of_nonneg_left (hDiff z hz) (hf₀ _)
    · simp [f,hz]
  have hPoint (z : ℂ) : |f z-diskSmoothedTest f r z|≤g z := by
    by_cases hz : z∈T
    · have hd := diskSmoothedTest_indicator_bounds S hS hr z
      change 0≤diskSmoothedTest f r z ∧ diskSmoothedTest f r z≤1 at hd
      rw [show g z=1 from Set.indicator_of_mem hz _]
      exact abs_le.mpr ⟨by linarith [hf₀ z,hd.2],by linarith [hf₁ z,hd.1]⟩
    · rw [diskSmoothedTest_indicator_eq_of_constant S hr z (hLayer z hz),sub_self,abs_zero]
      exact hg₀ z
  let F₁ (p : Ω) := ∑ i,f (X p i)
  let F₂ (p : Ω) := ∑ j,f (Y p j)
  let G₁ (p : Ω) := ∑ i,g (X p i)
  let G₂ (p : Ω) := ∑ j,g (Y p j)
  have hBound (p : Ω) : |F₁ p-F₂ p|≤G₁ p+G₂ p+k*(∫ z,K (p,z)) := by
    let a := ∑ i,diskSmoothedTest f r (X p i)
    let b := ∑ j,diskSmoothedTest f r (Y p j)
    have hMid : |a-b|≤k*(∫ z,K (p,z)) := by
      simpa only [abs_of_nonneg (hf₀ _),K,D] using abs_sum_diskSmoothed_sub_le (X p) (Y p) f hf hr
    calc
      _≤|F₁ p-a|+(|a-b|+|F₂ p-b|) := by
        rw [abs_sub_comm (F₂ p) b]
        exact (abs_sub_le _ a _).trans (add_le_add_right (abs_sub_le _ b _) _)
      _≤G₁ p+(k*(∫ z,K (p,z))+G₂ p) :=
        add_le_add (abs_sum_diskSmoothed_sub_le_layer (X p) f g r hPoint)
          (add_le_add hMid (abs_sum_diskSmoothed_sub_le_layer (Y p) f g r hPoint))
      _=_ := by ring
  have hFi : Integrable (fun p ↦ |F₁ p-F₂ p|) μ :=
    ((integrable_configurationTest_sum μ hX hfM hf₀ hf₁).sub
      (integrable_configurationTest_sum μ hY hfM hf₀ hf₁)).abs
  have hGi : Integrable (fun p ↦ G₁ p+G₂ p) μ :=
    (integrable_configurationTest_sum μ hX hgM hg₀ hg₁).add
      (integrable_configurationTest_sum μ hY hgM hg₀ hg₁)
  change (∫ p, |F₁ p-F₂ p| ∂μ)≤(∫ p,G₁ p+G₂ p ∂μ)+_
  calc
    _≤∫ p,G₁ p+G₂ p+k*(∫ z,K (p,z)) ∂μ :=
      integral_mono hFi (hGi.add (hKi.integral_prod_left.const_mul k)) hBound
    _=(∫ p,G₁ p+G₂ p ∂μ)+k*(∫ p,K p ∂μ.prod volume) := by
      rw [integral_add hGi (hKi.integral_prod_left.const_mul k),integral_const_mul,integral_prod _ hKi]
    _≤_ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hKbound hk)

end NHBandPoisson
