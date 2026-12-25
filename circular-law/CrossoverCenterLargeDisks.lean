module

public import CrossoverCenterPalmJensen
public import NHBandPoisson.CrossoverCenterDiskAsymptotics
public import NHBandPoisson.CrossoverCenterIntegerCounts
public import NHBandPoisson.CrossoverStationaryRankCalibration
public import NHBandPoisson.CrossoverCenterProcessInvariance

/-! The center process has asymptotically deterministic disk counts
after division by disk area in microscopic units. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped CompactlySupported ENNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 7000000 in
theorem IsCrossoverCenterPointProcess.tendsto_largeDiskCounts
    {τ : ℝ} (hτ : 0<τ) {ν : ProbabilityMeasure PlanarVagueMeasure} (hν : IsCrossoverCenterPointProcess τ ν) :
    Tendsto (fun R : ℝ ↦ (R^2)⁻¹ •
      (hν.memLp_windowMass hτ (measurableSet_closedBall (x:=0)) isBounded_closedBall).toLp
        (fun p : PlanarVagueMeasure ↦ p.measure.real (closedBall (0:ℂ) R)))
      atTop (𝓝 (Lp.const 2 (ν:Measure PlanarVagueMeasure) (1:ℝ))) ∧
    Tendsto (fun R : ℝ ↦ (crossoverPalmDensityMeasure (crossoverCenterReducedPalmDensity hτ)).real
      (ball (0:ℂ) R)/R^2) atTop (𝓝 1) ∧
    Tendsto (fun s : ℝ ↦
      (2*(∫ z,logarithmicDiskWeight (Real.sqrt s) z*crossoverCenterReducedPalmDensity hτ z))/s)
      atTop (𝓝 1) ∧
    (∀ j : ℕ,Tendsto (fun R : ℝ ↦ (∫ p : PlanarVagueMeasure,
      ((planarVagueWindowCount (closedBall (0:ℂ) R) p).descFactorial j:ℝ) ∂ν)/(R^2)^j)
      atTop (𝓝 1)) ∧
    (∀ j : ℕ,∃ C≥(0:ℝ),∀ᶠ R : ℝ in atTop,
      (∫ p : PlanarVagueMeasure,((planarVagueWindowCount (closedBall (0:ℂ) R) p:ℝ)/R^2)^j ∂ν)≤C) ∧
    Tendsto (fun R : ℝ ↦ ∫ p : PlanarVagueMeasure,
      ((planarVagueWindowCount (closedBall (0:ℂ) R) p:ℝ)/R^2-1)^2 ∂ν) atTop (𝓝 0) := by
  let μ := crossoverPalmDensityMeasure (crossoverCenterReducedPalmDensity hτ)
  let q := crossoverCenterReducedPalmDensity hτ
  let F := planarRadiusCutoff 1
  let a := ∫ z,F z
  have hF₀ (z : ℂ) : 0≤F z := (planarRadiusCutoffValue_bounds 1 z).1
  have hF₁ (z : ℂ) : F z≤1 := (planarRadiusCutoffValue_bounds 1 z).2
  have hFzero (z : ℂ) (hz : 2<‖z‖) : F z=0 :=
    planarRadiusCutoffValue_eq_zero 1 (by
      rw [mem_closedBall,dist_zero_right]
      norm_num
      exact hz)
  have ha : 0<a := by
    apply integral_pos_of_integrable_nonneg_nonzero F.continuous F.integrable hF₀ (x:=0)
    change F 0≠0
    rw [show F 0=1 from planarRadiusCutoffValue_eq_one 1 (by simp)]
    exact one_ne_zero
  let f : C_c(ℂ,ℝ) := a⁻¹ • F
  have hf (z : ℂ) : 0≤f z := mul_nonneg (inv_nonneg.mpr ha.le) (hF₀ z)
  have hf₁ (z : ℂ) : f z≤a⁻¹ := by
    change a⁻¹*F z≤a⁻¹
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hF₁ z) (inv_nonneg.mpr ha.le)
  have hfSupp (z : ℂ) (hz : 2<‖z‖) : f z=0 := by
    change a⁻¹*F z=0
    rw [hFzero z hz,mul_zero]
  have hOne : (∫ z,f z)=1 := by
    change (∫ z,a⁻¹*F z)=1
    rw [integral_const_mul,show (∫ z,F z)=a from rfl,inv_mul_cancel₀ ha.ne']
  let K (R : ℝ) (p : PlanarVagueMeasure) := p.measure.real (closedBall (0:ℂ) R)
  have hCount (R : ℝ) : MemLp (K R) 2 (ν:Measure PlanarVagueMeasure) :=
    hν.memLp_windowMass hτ measurableSet_closedBall isBounded_closedBall
  have hDom (p : PlanarVagueMeasure) : p.testIntegral f≤a⁻¹*K 2 p := by
    let B := closedBall (0:ℂ) 2
    let ρ := p.measure.restrict B
    let : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr (isCompact_closedBall (0:ℂ) 2).measure_lt_top.ne
    have hTest : p.testIntegral f=∫ z,f z ∂ρ := by
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ hfSupp z
        (lt_of_not_ge (by simpa only [B,mem_closedBall,dist_zero_right] using hz)))).symm
    have hFin : Integrable f ρ := (f.integrable (μ:=p.measure)).integrableOn
    rw [hTest]
    refine (integral_mono hFin (integrable_const _) hf₁).trans_eq ?_
    rw [integral_const,smul_eq_mul]
    have hReal : ρ.real univ=K 2 p := by
      change (p.measure.restrict B).real univ=p.measure.real B
      rw [Measure.real,Measure.restrict_apply_univ,← Measure.real]
    rw [hReal,mul_comm]
  have hZ : MemLp (PlanarVagueMeasure.testIntegral f) 2 (ν:Measure PlanarVagueMeasure) :=
    ((hCount 2).const_mul a⁻¹).mono' (PlanarVagueMeasure.continuous_testIntegral f).aestronglyMeasurable
      (.of_forall fun p ↦ by
        have hp : 0≤p.testIntegral f := integral_nonneg hf
        rw [Real.norm_of_nonneg hp]
        exact hDom p)
  have hMoment (j : ℕ) : Integrable (fun p : PlanarVagueMeasure ↦ (p.testIntegral f)^j) (ν:Measure PlanarVagueMeasure) := by
    refine ((hν.integrable_windowMass_pow hτ
      (B:=closedBall (0:ℂ) 2) measurableSet_closedBall isBounded_closedBall j).const_mul ((a⁻¹)^j)).mono'
        ((PlanarVagueMeasure.continuous_testIntegral f).measurable.pow_const _).aestronglyMeasurable
        (.of_forall fun p ↦ ?_)
    have hp : 0≤p.testIntegral f := integral_nonneg hf
    rw [Real.norm_of_nonneg (pow_nonneg hp _),← mul_pow]
    exact pow_le_pow_left₀ hp (hDom p) j
  have hνS (z : ℂ) : (ν:Measure PlanarVagueMeasure).map (PlanarVagueMeasure.translate z)=ν :=
    congrArg ProbabilityMeasure.toMeasure (hν.translate_eq hτ z)
  have hqC : Continuous q := continuous_crossoverCenterReducedPalmDensity hτ
  have hq₀ : ∀ z,0≤q z := crossoverCenterReducedPalmDensity_nonneg hτ
  have hLocal (R : ℝ) (_ : 0<R) : ∃ M : ℝ,∀ z∈closedBall (0:ℂ) R,q z≤M := by
    obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn hqC.continuousOn
    exact ⟨M,fun z hz ↦ by have h := hM z hz; rw [Real.norm_of_nonneg (hq₀ z)] at h; exact h⟩
  let : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_crossoverPalmDensityMeasure q hLocal
  obtain ⟨M,hM⟩ := hLocal 1 zero_lt_one
  have hM₀ : 0≤M := (hq₀ 0).trans (hM 0 (by simp))
  have hSmall (R : ℝ) (hR : 0<R) (hR₁ : R≤1) : μ.real (ball (0:ℂ) R)≤(M*Real.pi)*R^2 :=
    crossoverPalmDensityMeasure_ball_real_le q hR.le hM₀ fun z hz ↦ hM z (closedBall_subset_closedBall hR₁ hz)
  obtain ⟨C,D,hJ⟩ := exists_crossoverCenterReducedPalm_jensenBound hτ
  have hBound : ∀ᶠ R : ℝ in atTop,2*(∫ z,logarithmicDiskWeight R z ∂μ)≤R^2+C*R+D := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    rw [integral_crossoverPalmDensityMeasure_logarithmicDiskWeight q hqC.measurable hq₀]
    exact hJ R hR
  have hPair (R : ℝ) (hR : 2<R) := hν.integral_centerPalmCampbell hτ hR
    (crossoverCenterCanonicalFactorialDensity_rankOne hτ) f hf hfSupp hOne
  obtain ⟨hDisk,hPalm,hLog⟩ := tendsto_crossover_centerDiskCount_and_palmAverage
    hνS f hf hOne (show 0≤(2:ℝ) by norm_num) hfSupp hZ hCount μ
    (crossoverPalmDensityMeasure_singleton q 0)
    (fun R hR ↦ integrable_crossoverPalmDensityMeasure_logarithmicDiskWeight q hqC.measurable hq₀ hLocal hR)
    (M*Real.pi) C D hSmall (fun R hR ↦ hν.integral_closedBallMass hτ hR) hPair hBound
  have hLog' : Tendsto (fun s : ℝ ↦
      (2*(∫ z,logarithmicDiskWeight (Real.sqrt s) z*q z))/s) atTop (𝓝 1) := by
    refine (hLog.comp Real.tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    simp only [Function.comp_apply,Real.sq_sqrt hs]
    rw [integral_crossoverPalmDensityMeasure_logarithmicDiskWeight q hqC.measurable hq₀]
  let N (R : ℝ) (p : PlanarVagueMeasure) := planarVagueWindowCount (closedBall (0:ℂ) R) p
  have hNat (R : ℝ) : ∀ᵐ p ∂(ν:Measure PlanarVagueMeasure),(N R p:ℝ)=K R p :=
    hν.ae_windowMass_eq_count hτ measurableSet_closedBall isBounded_closedBall
  have hN (R : ℝ) : Measurable (N R) := measurable_planarVagueWindowCount measurableSet_closedBall
  have hI (R : ℝ) (j : ℕ) : Integrable (fun p ↦ (N R p:ℝ)^j) (ν:Measure PlanarVagueMeasure) :=
    (hν.integrable_windowMass_pow hτ (B:=closedBall (0:ℂ) R) measurableSet_closedBall isBounded_closedBall j).congr
      ((hNat R).mono fun p h ↦ congrArg (fun x : ℝ ↦ x^j) h.symm)
  have hM (j : ℕ) : ∃ C≥(0:ℝ),∀ᶠ R : ℝ in atTop,(∫ p,((N R p:ℝ)/R^2)^j ∂ν)≤C := by
    let c := (4*Real.pi)^j*(∫ p : PlanarVagueMeasure,(p.testIntegral f)^j ∂ν)
    refine ⟨c,mul_nonneg (by positivity) (integral_nonneg fun p ↦ pow_nonneg (integral_nonneg hf) _),?_⟩
    have hM := eventually_crossover_stationary_diskCount_pow_div_le hνS f hf hOne (r:=2)
      (by norm_num) hfSupp j (hMoment j)
    filter_upwards [hM] with R hR
    refine (le_of_eq (integral_congr_ae ?_)).trans hR.2
    exact (hNat R).mono fun p h ↦ by
      change ((N R p:ℝ)/R^2)^j=(K R p/R^2)^j
      rw [h]
  have hScale : Tendsto (fun R : ℝ ↦ R^2) atTop atTop :=
    tendsto_pow_atTop (by decide : (2:ℕ)≠0)
  have hVar : Tendsto (fun R : ℝ ↦ ∫ p,((N R p:ℝ)/R^2-1)^2 ∂ν) atTop (𝓝 0) := by
    refine ((tendsto_crossover_diskVariance_of_L2 K hCount hDisk).comp hScale).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    change (∫ p,(K (Real.sqrt (R^2)) p/R^2-1)^2 ∂ν)=_
    rw [Real.sqrt_sq hR]
    exact integral_congr_ae ((hNat R).mono fun p h ↦ by
      change (K R p/R^2-1)^2=((N R p:ℝ)/R^2-1)^2
      rw [h])
  refine ⟨hDisk,hPalm,hLog',?_,hM,hVar⟩
  intro j
  have h := tendsto_crossover_diskFactorialRatio (fun _ : ℝ ↦ (ν:Measure PlanarVagueMeasure))
    N (fun R : ℝ ↦ R^2) hN hScale hI hM hVar j
  simp only [integral_div] at h
  exact h

end NHBandPoisson
