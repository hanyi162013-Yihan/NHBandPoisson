module

public import NHBandPoisson.CrossoverStationaryDiskCount
public import NHBandPoisson.CrossoverCenterDiskJensenCalibration
public import NHBandPoisson.CrossoverPalmCampbellBounds
public import NHBandPoisson.CrossoverPalmDensityMeasure

/-! The large-disk center estimate from the first and second moment
identities of a stationary configuration law and its Palm Jensen bound. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal CompactlySupported Topology

namespace NHBandPoisson

set_option maxHeartbeats 5400000 in
theorem tendsto_crossover_centerDiskCount_and_palmAverage
    {ν : Measure PlanarVagueMeasure} [IsProbabilityMeasure ν] [ν.InnerRegularCompactLTTop]
    (hν : ∀ a : ℂ,ν.map (PlanarVagueMeasure.translate a)=ν)
    (f : C_c(ℂ,ℝ)) (hf : ∀ z,0≤f z) (hOne : (∫ z : ℂ,f z)=1)
    {r : ℝ} (hr : 0≤r) (hSupport : ∀ z : ℂ,r<‖z‖ → f z=0)
    (hZ : MemLp (PlanarVagueMeasure.testIntegral f) 2 ν)
    (hCount : ∀ R : ℝ,MemLp (fun p : PlanarVagueMeasure ↦ p.measure.real (closedBall (0:ℂ) R)) 2 ν)
    (μ : Measure ℂ) [IsLocallyFiniteMeasure μ] (hAtom : μ {0}=0)
    (hInt : ∀ R>0,Integrable (logarithmicDiskWeight R) μ)
    (A B D : ℝ) (hBound : ∀ R>0,R≤1 → μ.real (ball (0:ℂ) R)≤A*R^2)
    (hIntensity : ∀ R>0,(∫ p : PlanarVagueMeasure,p.measure.real (closedBall (0:ℂ) R) ∂ν)=R^2)
    (hPair : ∀ R>r,(∫ p : PlanarVagueMeasure,p.testIntegral f*p.measure.real (closedBall (0:ℂ) R) ∂ν)=
      Real.pi⁻¹+Real.pi⁻¹*(∫ y,f y*μ.real (closedBall (-y) R)))
    (hJensen : ∀ᶠ R : ℝ in atTop,2*(∫ z,logarithmicDiskWeight R z ∂μ)≤R^2+B*R+D) :
    Tendsto (fun R : ℝ ↦ (R^2)⁻¹ •
      (hCount R).toLp (fun p : PlanarVagueMeasure ↦ p.measure.real (closedBall (0:ℂ) R)))
      atTop (𝓝 (Lp.const 2 ν (1:ℝ))) ∧
    Tendsto (fun R : ℝ ↦ μ.real (ball (0:ℂ) R)/R^2) atTop (𝓝 1) ∧
    Tendsto (fun R : ℝ ↦ 2*(∫ z,logarithmicDiskWeight R z ∂μ)/R^2) atTop (𝓝 1) := by
  let e := Lp.const 2 ν (1:ℝ)
  let K (R : ℝ) (p : PlanarVagueMeasure) := p.measure.real (closedBall (0:ℂ) R)
  let Q (R : ℝ) := (hCount R).toLp (K R)
  let Z := hZ.toLp (PlanarVagueMeasure.testIntegral f)
  let intensity := Real.pi⁻¹
  have hIntensity_pos : 0 < intensity := inv_pos.mpr Real.pi_pos
  obtain ⟨Y,_,hDisk,hInner⟩ := tendsto_crossover_stationary_normalizedDiskCount
    hν f hf hOne hr hSupport hZ hCount
  have he : ‖e‖=1 := by
    unfold e
    rw [Lp.norm_const' 2 ν (1:ℝ) (by norm_num) (by simp)]
    simp [Measure.real]
  have hMeanAt (R : ℝ) (hR : 0<R) : inner ℝ e (Q R)=R^2 := by
    rw [L2.inner_def,← hIntensity R hR]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const (p:=2) (μ:=ν) (c:=(1:ℝ)), (hCount R).coeFn_toLp] with p hp hK
    change inner ℝ (e p) (Q R p)=K R p
    rw [Real.inner_apply,show e p=1 from hp,show Q R p=K R p from hK,one_mul]
  have hMean : inner ℝ e Y=intensity := by
    have hT := (innerSL ℝ e).continuous.continuousAt.tendsto.comp hDisk
    have hTerm : ∀ᶠ R : ℝ in atTop,innerSL ℝ e ((Real.pi*R^2)⁻¹ • Q R)=intensity := by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
      rw [innerSL_apply_apply,real_inner_smul_right,hMeanAt R hR]
      unfold intensity
      field_simp [hR.ne',Real.pi_pos.ne']
    exact tendsto_nhds_unique hT (tendsto_const_nhds.congr' (hTerm.mono fun _ hR ↦ hR.symm))
  have hPairAt (R : ℝ) (hR : r<R) :
      inner ℝ Z (Q R)=intensity+intensity*(∫ y,f y*μ.real (closedBall (-y) R)) := by
    rw [← hPair R hR,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hZ.coeFn_toLp,(hCount R).coeFn_toLp] with p hz hK
    change inner ℝ (Z p) (Q R p)=p.testIntegral f*K R p
    rw [Real.inner_apply,show Z p=p.testIntegral f from hz,show Q R p=K R p from hK]
  have hCampbell : ∀ᶠ R : ℝ in atTop,
      inner ℝ Z (Q (R-(r+1)))-intensity ≤ intensity*μ.real (ball (0:ℂ) R) ∧
      intensity*μ.real (ball (0:ℂ) R) ≤ inner ℝ Z (Q (R+(r+1)))-intensity := by
    filter_upwards [eventually_gt_atTop (2*r+1)] with R hR
    have hLo : r<R-(r+1) := by linarith
    have hUp : r<R+(r+1) := by linarith
    rw [hPairAt _ hLo,hPairAt _ hUp,add_sub_cancel_left,add_sub_cancel_left]
    obtain ⟨hl,hu⟩ := crossover_pinTest_shiftedDiskMass_bounds μ f hf hOne (R:=R) hSupport
    exact ⟨mul_le_mul_of_nonneg_left hl hIntensity_pos.le,mul_le_mul_of_nonneg_left hu hIntensity_pos.le⟩
  obtain ⟨hY,hPalm,hLog⟩ := crossover_centerDiskProjection_eq_constant_of_palmJensen
    Q Z Y e he hMean μ hAtom hInt A B D (r+1) hBound hDisk hInner hCampbell hJensen
  refine ⟨?_,hPalm,hLog⟩
  have h := hDisk.const_smul Real.pi
  rw [hY,smul_smul,mul_inv_cancel₀ Real.pi_pos.ne',one_smul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  change Real.pi • ((Real.pi*R^2)⁻¹ • Q R)=(R^2)⁻¹ • Q R
  rw [smul_smul]
  congr 1
  field_simp [Real.pi_pos.ne',hR.ne']


theorem tendsto_crossover_centerDiskCount_of_stationary_palmDensity
    {ν : Measure PlanarVagueMeasure} [IsProbabilityMeasure ν] [ν.InnerRegularCompactLTTop]
    (hν : ∀ a : ℂ,ν.map (PlanarVagueMeasure.translate a)=ν)
    (f : C_c(ℂ,ℝ)) (hf : ∀ z,0≤f z) (hOne : (∫ z : ℂ,f z)=1)
    {r : ℝ} (hr : 0≤r) (hSupport : ∀ z : ℂ,r<‖z‖ → f z=0)
    (hZ : MemLp (PlanarVagueMeasure.testIntegral f) 2 ν)
    (hCount : ∀ R : ℝ,MemLp (fun p : PlanarVagueMeasure ↦ p.measure.real (closedBall (0:ℂ) R)) 2 ν)
    (p : ℕ→ℂ→ℝ) (q : ℂ→ℝ) (hq : Measurable q) (hPos : ∀ z,0≤q z)
    (hLocal : ∀ R>0,∃ M : ℝ,∀ z∈closedBall (0:ℂ) R,q z≤M)
    (hp : ∀ᶠ n in atTop,Measurable (p n))
    (hBound : ∀ R>0,∃ M : ℝ,∀ᶠ n in atTop,∀ u∈closedBall (0:ℂ) R,‖p n u‖≤M)
    (hLimit : ∀ u,Tendsto (fun n ↦ p n u) atTop (𝓝 (q u)))
    (B D : ℝ)
    (hIntensity : ∀ R>0,(∫ x : PlanarVagueMeasure,x.measure.real (closedBall (0:ℂ) R) ∂ν)=R^2)
    (hPair : ∀ R>r,(∫ x : PlanarVagueMeasure,x.testIntegral f*x.measure.real (closedBall (0:ℂ) R) ∂ν)=
      Real.pi⁻¹+Real.pi⁻¹*(∫ y,f y*(crossoverPalmDensityMeasure q).real (closedBall (-y) R)))
    (hJensen : ∀ R>0,∀ᶠ n in atTop,
      2*(∫ z : ℂ,logarithmicDiskWeight R z*p n z)≤R^2+B*R+D) :
    Tendsto (fun R : ℝ ↦ (R^2)⁻¹ •
      (hCount R).toLp (fun x : PlanarVagueMeasure ↦ x.measure.real (closedBall (0:ℂ) R)))
      atTop (𝓝 (Lp.const 2 ν (1:ℝ))) ∧
    Tendsto (fun s : ℝ ↦ 2*(∫ z : ℂ,logarithmicDiskWeight (Real.sqrt s) z*q z)/s) atTop (𝓝 1) := by
  let μ := crossoverPalmDensityMeasure q
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_crossoverPalmDensityMeasure q hLocal
  obtain ⟨M,hM⟩ := hLocal 1 zero_lt_one
  have hM₀ : 0≤M := (hPos 0).trans (hM 0 (by simp))
  have hSmall (R : ℝ) (hR : 0<R) (hR₁ : R≤1) : μ.real (ball (0:ℂ) R)≤(M*Real.pi)*R^2 :=
    crossoverPalmDensityMeasure_ball_real_le q hR.le hM₀ fun z hz ↦ hM z (closedBall_subset_closedBall hR₁ hz)
  have hJ := crossover_centerPalmJensen_of_density_convergence p q hq hPos hp hBound hLimit B D hJensen
  have hJ' : ∀ᶠ R : ℝ in atTop,2*(∫ z,logarithmicDiskWeight R z ∂μ)≤R^2+B*R+D := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR using hJ R hR
  obtain ⟨hDisk,_,hLog⟩ := tendsto_crossover_centerDiskCount_and_palmAverage hν f hf hOne hr hSupport
    hZ hCount μ (crossoverPalmDensityMeasure_singleton q 0)
    (fun R hR ↦ integrable_crossoverPalmDensityMeasure_logarithmicDiskWeight q hq hPos hLocal hR)
    (M*Real.pi) B D hSmall hIntensity hPair hJ'
  refine ⟨hDisk,(hLog.comp Real.tendsto_sqrt_atTop).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  simp only [Function.comp_apply,Real.sq_sqrt hs]
  rw [integral_crossoverPalmDensityMeasure_logarithmicDiskWeight q hq hPos]

end NHBandPoisson
