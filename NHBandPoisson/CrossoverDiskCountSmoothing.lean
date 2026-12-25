module

public import NHBandPoisson.CrossoverStationaryTranslation
public import Mathlib.MeasureTheory.Integral.Prod

/-! Smoothing a disk count against a compactly supported mass-one
test changes its radius by at most the support radius of the test. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped CompactlySupported ENNReal Topology

namespace NHBandPoisson

theorem PlanarVagueMeasure.testIntegral_translate (f : C_c(ℂ,ℝ)) (a : ℂ)
    (p : PlanarVagueMeasure) :
    (p.translate a).testIntegral f=∫ z,f (z-a) ∂p.measure := by
  change (∫ z,f z ∂p.measure.map (fun z ↦ z-a))=_
  exact integral_map (measurable_id.sub_const a).aemeasurable
    f.continuous.measurable.aestronglyMeasurable

private theorem integral_translate_neg_test (f : C_c(ℂ,ℝ)) (z : ℂ) :
    (∫ x : ℂ,f (z-x))=∫ x : ℂ,f x := by
  let e := (MeasurableEquiv.neg ℂ).trans (MeasurableEquiv.addLeft z)
  have hPres : MeasurePreserving e (volume : Measure ℂ) volume :=
    (measurePreserving_add_left volume z).comp (Measure.measurePreserving_neg volume)
  exact hPres.integral_comp' f

def crossoverDiskSmoothingKernel (f : C_c(ℂ,ℝ)) (R : ℝ) (z : ℂ) : ℝ :=
  ∫ x in closedBall (0:ℂ) R,f (z-x)

theorem measurable_crossoverDiskSmoothingKernel (f : C_c(ℂ,ℝ)) (R : ℝ) :
    Measurable (crossoverDiskSmoothingKernel f R) := by
  have h : Continuous (fun p : ℂ × ℂ ↦ f (p.1-p.2)) :=
    f.continuous.comp (continuous_fst.sub continuous_snd)
  exact (h.measurable.stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (closedBall (0:ℂ) R))).measurable

theorem crossoverDiskSmoothingKernel_nonneg (f : C_c(ℂ,ℝ)) (hf : ∀ z,0≤f z) (R : ℝ) (z : ℂ) :
    0≤crossoverDiskSmoothingKernel f R z := integral_nonneg (fun _ ↦ hf _)

theorem crossoverDiskSmoothingKernel_le_one (f : C_c(ℂ,ℝ)) (hf : ∀ z,0≤f z)
    (hOne : (∫ z : ℂ,f z)=1) (R : ℝ) (z : ℂ) :
    crossoverDiskSmoothingKernel f R z≤1 := by
  have hPres : MeasurePreserving (fun x : ℂ ↦ z-x) volume volume :=
    (measurePreserving_add_left (volume : Measure ℂ) z).comp (Measure.measurePreserving_neg volume)
  have hBase : Integrable f (volume : Measure ℂ) := f.integrable
  have hInt : Integrable (fun x : ℂ ↦ f (z-x)) := hPres.integrable_comp_of_integrable hBase
  unfold crossoverDiskSmoothingKernel
  refine (setIntegral_le_integral hInt (ae_of_all _ (fun _ ↦ hf _))).trans_eq ?_
  rw [integral_translate_neg_test f z,hOne]

theorem crossoverDiskSmoothingKernel_eq_one_on_inner (f : C_c(ℂ,ℝ)) {a R : ℝ}
    (hSupport : ∀ z : ℂ,a<‖z‖ → f z=0) (hOne : (∫ z : ℂ,f z)=1)
    {z : ℂ} (hz : z∈closedBall (0:ℂ) (R-a)) :
    crossoverDiskSmoothingKernel f R z=1 := by
  unfold crossoverDiskSmoothingKernel
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,integral_translate_neg_test f z,hOne]
  intro x hx
  rw [mem_closedBall,dist_zero_right] at hz hx
  apply hSupport
  have h := norm_sub_norm_le x z
  rw [norm_sub_rev] at h
  linarith [lt_of_not_ge hx]

theorem crossoverDiskSmoothingKernel_eq_zero_outside (f : C_c(ℂ,ℝ)) {a R : ℝ}
    (hSupport : ∀ z : ℂ,a<‖z‖ → f z=0)
    {z : ℂ} (hz : z∉closedBall (0:ℂ) (R+a)) :
    crossoverDiskSmoothingKernel f R z=0 := by
  unfold crossoverDiskSmoothingKernel
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hSupport (z-x) ?_
  rw [mem_closedBall,dist_zero_right] at hx hz
  linarith [norm_sub_norm_le z x,lt_of_not_ge hz]

set_option maxHeartbeats 4000000 in
theorem crossover_smoothed_count_disk_bounds (f : C_c(ℂ,ℝ)) (hf : ∀ z,0≤f z)
    (hOne : (∫ z : ℂ,f z)=1) {a R : ℝ} (ha : 0≤a)
    (hSupport : ∀ z : ℂ,a<‖z‖ → f z=0) (p : PlanarVagueMeasure) :
    let I := ∫ x in closedBall (0:ℂ) R,(p.translate x).testIntegral f
    p.measure.real (closedBall (0:ℂ) (R-a))≤I ∧
      I≤p.measure.real (closedBall (0:ℂ) (R+a)) := by
  intro I
  let D := closedBall (0:ℂ) R
  let A := closedBall (0:ℂ) (R+a)
  let B := closedBall (0:ℂ) (R-a)
  let μ := (volume : Measure ℂ).restrict D
  let ν := p.measure.restrict A
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  let g (q : ℂ × ℂ) : ℝ := f (q.2-q.1)
  have hG : Measurable g := f.continuous.measurable.comp (measurable_snd.sub measurable_fst)
  have hBound (q : ℂ × ℂ) : ‖g q‖≤‖f.toBoundedContinuousFunction‖ :=
    BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction (q.2-q.1)
  have hInt : Integrable g (μ.prod ν) :=
    Integrable.of_bound hG.aestronglyMeasurable _ (ae_of_all _ hBound)
  have hI : I=∫ z,crossoverDiskSmoothingKernel f R z ∂ν := by
    calc
      _ = ∫ x,∫ z,g (x,z) ∂ν ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x hx
        rw [PlanarVagueMeasure.testIntegral_translate]
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        apply hSupport
        rw [mem_closedBall,dist_zero_right] at hx
        have hz' : R+a<‖z‖ := lt_of_not_ge (fun h ↦ hz (by
          simpa only [A,mem_closedBall,dist_zero_right] using h))
        linarith [norm_sub_norm_le z x]
      _ = _ := integral_integral_swap hInt
  let K := crossoverDiskSmoothingKernel f R
  have hK : Integrable K ν := Integrable.of_bound
    (measurable_crossoverDiskSmoothingKernel f R).aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (crossoverDiskSmoothingKernel_nonneg f hf R z)]
      exact crossoverDiskSmoothingKernel_le_one f hf hOne R z)
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBA : B⊆A := closedBall_subset_closedBall (by linarith)
  have hLower (z : ℂ) : B.indicator (fun _ ↦ (1:ℝ)) z≤K z := by
    by_cases hz : z∈B
    · rw [indicator_of_mem hz]
      exact le_of_eq (crossoverDiskSmoothingKernel_eq_one_on_inner f hSupport hOne hz).symm
    · rw [indicator_of_notMem hz]
      exact crossoverDiskSmoothingKernel_nonneg f hf R z
  have hLowerIntegral := integral_mono
    ((integrable_const (1:ℝ)).indicator hB) hK hLower
  have hUpperIntegral := integral_mono hK (integrable_const (1:ℝ))
    (crossoverDiskSmoothingKernel_le_one f hf hOne R)
  have hνB : ν.real B=p.measure.real B := by
    unfold ν Measure.real
    rw [Measure.restrict_apply hB,inter_eq_left.mpr hBA]
  rw [integral_indicator hB,setIntegral_const,hνB,smul_eq_mul,mul_one] at hLowerIntegral
  rw [integral_const,smul_eq_mul,mul_one] at hUpperIntegral
  have hνUniv : ν.real univ=p.measure.real A := by
    simp [ν,Measure.real,Measure.restrict_apply MeasurableSet.univ]
  rw [hI]
  exact ⟨hLowerIntegral,hUpperIntegral.trans_eq hνUniv⟩

end NHBandPoisson
