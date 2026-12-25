module

public import NHBandPoisson.CrossoverStationaryPointwiseAverage
public import NHBandPoisson.CrossoverDiskCountSmoothing
public import NHBandPoisson.PlanarVagueBorelWindowMass
public import Mathlib.Analysis.Convex.Integral

/-! Stationarity and one local count moment bound the moments of
area-normalized counts in arbitrarily large disks. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal CompactlySupported Topology

namespace NHBandPoisson

set_option maxHeartbeats 4000000 in
theorem integrable_and_integral_crossover_smoothedDiskCount_pow
    {ν : Measure PlanarVagueMeasure} [IsProbabilityMeasure ν]
    (hν : ∀ a : ℂ,ν.map (PlanarVagueMeasure.translate a)=ν)
    (f : C_c(ℂ,ℝ)) (hf : ∀ z,0≤f z) (m : ℕ)
    (hM : Integrable (fun p : PlanarVagueMeasure ↦ (p.testIntegral f)^m) ν)
    {R : ℝ} (hR : 0<R) :
    let S (p : PlanarVagueMeasure) := (∫ a in closedBall (0:ℂ) R,(p.translate a).testIntegral f)/(Real.pi*R^2)
    Integrable (fun p ↦ S p^m) ν ∧
      (∫ p,S p^m ∂ν)≤∫ p,(p.testIntegral f)^m ∂ν := by
  intro S
  let z := PlanarVagueMeasure.testIntegral f
  let D := closedBall (0:ℂ) R
  let c := Real.pi*R^2
  let C := ENNReal.ofReal c
  let σ := C⁻¹ • (volume : Measure ℂ).restrict D
  have hc : 0<c := mul_pos Real.pi_pos (sq_pos_of_pos hR)
  have hC₀ : C≠0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hArea : (volume : Measure ℂ) D=C := by
    unfold C c D
    rw [Complex.volume_closedBall,mul_comm,← ENNReal.ofReal_pow hR.le,
      ← ENNReal.ofReal_coe_nnreal,NNReal.coe_real_pi,← ENNReal.ofReal_mul Real.pi_pos.le]
  have : IsProbabilityMeasure σ := ⟨by
    rw [show σ=C⁻¹ • (volume : Measure ℂ).restrict D from rfl,
      Measure.smul_apply,Measure.restrict_apply_univ,hArea,smul_eq_mul,
      ENNReal.inv_mul_cancel hC₀ ENNReal.ofReal_ne_top]⟩
  have hCont (p : PlanarVagueMeasure) : Continuous (fun a : ℂ ↦ z (p.translate a)) :=
    (PlanarVagueMeasure.continuous_testIntegral f).comp
      (PlanarVagueMeasure.continuous_translate_joint.comp (continuous_const.prodMk continuous_id))
  have hNorm (p : PlanarVagueMeasure) : S p=∫ a,z (p.translate a) ∂σ := by
    unfold S σ
    rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal hc.le,smul_eq_mul,div_eq_inv_mul]
  have hJ (p : PlanarVagueMeasure) : S p^m≤∫ a,(z (p.translate a))^m ∂σ := by
    rw [hNorm]
    have hI : IntegrableOn (fun a ↦ z (p.translate a)) D (volume : Measure ℂ) :=
      (hCont p).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hIpow : IntegrableOn (fun a ↦ (z (p.translate a))^m) D (volume : Measure ℂ) :=
      ((hCont p).pow m).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    exact (convexOn_pow m).map_integral_le ((continuous_id.pow m).continuousOn)
      isClosed_Ici (ae_of_all _ fun _ ↦ integral_nonneg hf)
      (hI.smul_measure (ENNReal.inv_ne_top.mpr hC₀))
      (hIpow.smul_measure (ENNReal.inv_ne_top.mpr hC₀))
  have hNonneg (p : PlanarVagueMeasure) : 0≤S p := by
    rw [hNorm]
    exact integral_nonneg fun _ ↦ integral_nonneg hf
  have hMeas : Measurable S := by
    have hZ : Measurable (fun p : PlanarVagueMeasure × ℂ ↦ z (p.1.translate p.2)) :=
      (PlanarVagueMeasure.continuous_testIntegral f).measurable.comp
        PlanarVagueMeasure.continuous_translate_joint.measurable
    exact (hZ.stronglyMeasurable.integral_prod_right'
      (ν:=(volume : Measure ℂ).restrict D)).measurable.div_const c
  let g (p : ℂ × PlanarVagueMeasure) := (z (p.2.translate p.1))^m
  have hG : Integrable g (σ.prod ν) :=
    (measurePreserving_crossoverStationaryTranslation_prod σ hν).integrable_comp_of_integrable (hM.comp_snd σ)
  have hI := hG.integral_prod_right
  have hSI : Integrable (fun p ↦ S p^m) ν := by
    refine hI.mono' (hMeas.pow_const m).aestronglyMeasurable ?_
    exact ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (hNonneg p) _)]
      exact hJ p
  refine ⟨hSI,(integral_mono hSI hI hJ).trans_eq ?_⟩
  rw [← integral_integral_swap (f:=fun a p ↦ g (a,p)) hG]
  have hFix (a : ℂ) : (∫ p,g (a,p) ∂ν)=∫ p,z p^m ∂ν := by
    let F (p : PlanarVagueMeasure) := z p^m
    have hF : Measurable F := (PlanarVagueMeasure.continuous_testIntegral f).measurable.pow_const m
    have hT := (PlanarVagueMeasure.continuous_translate_fixed a).measurable
    have h := integral_map (μ:=ν) hT.aemeasurable (f:=F) hF.aestronglyMeasurable
    rw [hν a] at h
    exact h.symm
  simp_rw [hFix]
  simp [z]

theorem eventually_crossover_stationary_diskCount_pow_div_le
    {ν : Measure PlanarVagueMeasure} [IsProbabilityMeasure ν]
    (hν : ∀ a : ℂ,ν.map (PlanarVagueMeasure.translate a)=ν)
    (f : C_c(ℂ,ℝ)) (hf : ∀ z,0≤f z) (hOne : (∫ z : ℂ,f z)=1)
    {r : ℝ} (hr : 0≤r) (hSupport : ∀ z : ℂ,r<‖z‖ → f z=0) (m : ℕ)
    (hM : Integrable (fun p : PlanarVagueMeasure ↦ (p.testIntegral f)^m) ν) :
    ∀ᶠ R : ℝ in atTop,
      let K (p : PlanarVagueMeasure) := p.measure.real (closedBall (0:ℂ) R)/R^2
      Integrable (fun p ↦ K p^m) ν ∧
        (∫ p,K p^m ∂ν)≤(4*Real.pi)^m*(∫ p,(p.testIntegral f)^m ∂ν) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop r] with R hR hrR
  intro K
  have hR₀ : 0<R := zero_lt_one.trans_le hR
  let S (p : PlanarVagueMeasure) :=
    (∫ a in closedBall (0:ℂ) (R+r),(p.translate a).testIntegral f)/(Real.pi*(R+r)^2)
  have hRad : 0<R+r := add_pos_of_pos_of_nonneg hR₀ hr
  obtain ⟨hI,hE⟩ := integrable_and_integral_crossover_smoothedDiskCount_pow hν f hf m hM hRad
  change Integrable (fun p ↦ S p^m) ν at hI
  change (∫ p,S p^m ∂ν)≤_ at hE
  have hK : Measurable K := (PlanarVagueMeasure.measurable_borelWindowMass
    isClosed_closedBall.measurableSet isBounded_closedBall).div_const (R^2)
  have hS (p : PlanarVagueMeasure) : 0≤S p :=
    div_nonneg (integral_nonneg fun _ ↦ integral_nonneg hf) (by positivity)
  have hGeom : Real.pi*(R+r)^2≤4*Real.pi*R^2 := by
    have h := pow_le_pow_left₀ hRad.le (show R+r≤2*R by linarith) 2
    calc
      _ ≤ Real.pi*(2*R)^2 := mul_le_mul_of_nonneg_left h Real.pi_pos.le
      _ = _ := by ring
  let C := (4*Real.pi)^m
  have hDom (p : PlanarVagueMeasure) : K p^m≤C*S p^m := by
    have h₀ : 0≤K p := div_nonneg measureReal_nonneg (sq_nonneg _)
    have hSm := (crossover_smoothed_count_disk_bounds f hf hOne (R:=R+r) hr hSupport p).1
    rw [add_sub_cancel_right] at hSm
    have hScale : K p≤(4*Real.pi)*S p := by
      unfold K
      apply (div_le_iff₀ (sq_pos_of_pos hR₀)).mpr
      refine hSm.trans ?_
      have hRe : (∫ a in closedBall (0:ℂ) (R+r),(p.translate a).testIntegral f)=
          Real.pi*(R+r)^2*S p := by
        unfold S
        field_simp [Real.pi_pos.ne',hRad.ne']
      rw [hRe]
      calc
        _ ≤ (4*Real.pi*R^2)*S p := mul_le_mul_of_nonneg_right hGeom (hS p)
        _ = _ := by ring
    exact (pow_le_pow_left₀ h₀ hScale m).trans_eq (mul_pow _ _ _)
  have hDomInt := hI.const_mul C
  have hInt : Integrable (fun p ↦ K p^m) ν := by
    refine hDomInt.mono' (hK.pow_const m).aestronglyMeasurable ?_
    exact ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (div_nonneg measureReal_nonneg (sq_nonneg R)) _)]
      exact hDom p
  refine ⟨hInt,(integral_mono hInt hDomInt hDom).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hE (by unfold C; positivity)


theorem integrable_crossover_stationary_diskCount_pow
    {ν : Measure PlanarVagueMeasure} [IsProbabilityMeasure ν]
    (hν : ∀ a : ℂ,ν.map (PlanarVagueMeasure.translate a)=ν)
    (f : C_c(ℂ,ℝ)) (hf : ∀ z,0≤f z) (hOne : (∫ z : ℂ,f z)=1)
    {r : ℝ} (hr : 0≤r) (hSupport : ∀ z : ℂ,r<‖z‖ → f z=0) (m : ℕ)
    (hM : Integrable (fun p : PlanarVagueMeasure ↦ (p.testIntegral f)^m) ν) (R : ℝ) :
    Integrable (fun p : PlanarVagueMeasure ↦ (p.measure.real (closedBall (0:ℂ) R))^m) ν := by
  obtain ⟨S,hS,hMom⟩ := ((eventually_ge_atTop (max 1 R)).and
    (eventually_crossover_stationary_diskCount_pow_div_le hν f hf hOne hr hSupport m hM)).exists
  have hR : R≤S := (le_max_right _ _).trans hS
  have hS₀ : 0<S := zero_lt_one.trans_le ((le_max_left _ _).trans hS)
  have hLarge : Integrable (fun p : PlanarVagueMeasure ↦ (p.measure.real (closedBall (0:ℂ) S))^m) ν := by
    have h := hMom.1.const_mul ((S^2)^m)
    convert h using 1
    funext p
    simp only [div_pow]
    field_simp [hS₀.ne']
  have hMeas : Measurable (fun p : PlanarVagueMeasure ↦ (p.measure.real (closedBall (0:ℂ) R))^m) :=
    (PlanarVagueMeasure.measurable_borelWindowMass isClosed_closedBall.measurableSet
      isBounded_closedBall).pow_const m
  refine hLarge.mono' hMeas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg measureReal_nonneg _)]
  exact pow_le_pow_left₀ measureReal_nonneg
    (measureReal_mono (closedBall_subset_closedBall hR) (isCompact_closedBall (0:ℂ) S).measure_lt_top.ne) m

end NHBandPoisson
