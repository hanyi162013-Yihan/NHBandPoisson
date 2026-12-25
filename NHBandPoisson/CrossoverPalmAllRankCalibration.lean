module

public import NHBandPoisson.CrossoverStationaryRankCalibration
public import NHBandPoisson.CrossoverPalmDensityCalibration

/-! A common scalar multiplier at each rank is fixed by the Palm
Jensen bound and the paired center and bulk factorial limits. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric
open scoped Topology CompactlySupported

namespace NHBandPoisson

set_option maxHeartbeats 6200000 in
theorem crossover_allRankMultipliers_eq_one_of_stationary_center_and_bulk_palm
    {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure PlanarVagueMeasure} [IsProbabilityMeasure ν]
    (hν : ∀ a : ℂ,ν.map (PlanarVagueMeasure.translate a)=ν)
    (f : C_c(ℂ,ℝ)) (hf : ∀ z,0≤f z) (hOne : (∫ z : ℂ,f z)=1)
    {r : ℝ} (hr : 0≤r) (hSupport : ∀ z : ℂ,r<‖z‖ → f z=0)
    (hMoment : ∀ j : ℕ,Integrable (fun p : PlanarVagueMeasure ↦ (p.testIntegral f)^j) ν)
    (hCount : ∀ R,MemLp (fun x : PlanarVagueMeasure ↦ x.measure.real (closedBall (0:ℂ) R)) 2 ν)
    (hMean : ∀ R>0,(∫ x : PlanarVagueMeasure,x.measure.real (closedBall (0:ℂ) R) ∂ν)=R^2)
    (hCenter : Tendsto (fun R : ℝ ↦ (R^2)⁻¹ • (hCount R).toLp
      (fun x : PlanarVagueMeasure ↦ x.measure.real (closedBall (0:ℂ) R)))
      atTop (𝓝 (Lp.const 2 ν (1:ℝ))))
    (N₀ : ℝ→PlanarVagueMeasure→ℕ) (hN₀ : ∀ s,Measurable (N₀ s))
    (hNat : ∀ s,∀ᵐ x ∂ν,(N₀ s x:ℝ)=x.measure.real (closedBall (0:ℂ) (Real.sqrt s)))
    (μ : ℝ→ℕ→Measure Ω) [∀ s n,IsProbabilityMeasure (μ s n)]
    (N : ℝ→ℕ→Ω→ℕ) (θ : ℕ→ℝ)
    (hN : ∀ s n,Measurable (N s n))
    (hI : ∀ s n j,Integrable (fun x ↦ (N s n x:ℝ)^j) (μ s n))
    (hθ₀ : θ 0=1) (hθ₁ : θ 1=1)
    (hCompare : ∀ j : ℕ,∀ᶠ s in atTop,
      Tendsto (fun n ↦ ∫ x,((N s n x).descFactorial j:ℝ)/s^j ∂μ s n) atTop
        (𝓝 (θ j*(∫ x,((N₀ s x).descFactorial j:ℝ)/s^j ∂ν))))
    (p : ℕ→ℂ→ℝ) (q : ℂ→ℝ) (C D : ℝ)
    (hp : ∀ᶠ n in atTop,Measurable (p n))
    (hBound : ∀ R>0,∃ M : ℝ,∀ᶠ n in atTop,∀ u∈closedBall (0:ℂ) R,‖p n u‖≤M)
    (hLimit : ∀ u,Tendsto (fun n ↦ p n u) atTop (𝓝 (θ 2*q u)))
    (hJensen : ∀ R>0,∀ᶠ n in atTop,
      2*(∫ z : ℂ,logarithmicDiskWeight R z*p n z)≤R^2+C*R+D)
    (hA : Tendsto (fun s ↦ 2*(∫ z : ℂ,logarithmicDiskWeight (Real.sqrt s) z*q z)/s)
      atTop (𝓝 1)) : ∀ m,θ m=1 := by
  let B (s : ℝ) := ∫ x,((N₀ s x).descFactorial 2:ℝ) ∂ν
  have hB : Tendsto (fun s ↦ B s/s^2) atTop (𝓝 1) :=
    tendsto_crossover_centerCount_secondFactorial hCount hMean hCenter N₀ hNat
  have hBulkMean : ∀ᶠ s in atTop,Tendsto (fun n ↦ ∫ x,(N s n x:ℝ)/s ∂μ s n) atTop (𝓝 1) := by
    filter_upwards [eventually_gt_atTop (0:ℝ),hCompare 1] with s hs h
    simp only [Nat.descFactorial_one,pow_one,hθ₁,one_mul] at h
    have hM : (∫ x,(N₀ s x:ℝ) ∂ν)=s := by
      calc
        _ = ∫ x : PlanarVagueMeasure,x.measure.real (closedBall (0:ℂ) (Real.sqrt s)) ∂ν :=
          integral_congr_ae (hNat s)
        _ = s := (hMean _ (Real.sqrt_pos.mpr hs)).trans (Real.sq_sqrt hs.le)
    simpa only [integral_div,hM,div_self hs.ne'] using h
  have hBulkSecond : ∀ᶠ s in atTop,Tendsto (fun n ↦
      ∫ x,((N s n x).descFactorial 2:ℝ)/s^2 ∂μ s n) atTop (𝓝 (θ 2*(B s/s^2))) := by
    filter_upwards [hCompare 2] with s h
    rwa [show B s/s^2=(∫ x,((N₀ s x).descFactorial 2:ℝ)/s^2 ∂ν) from (integral_div _ _).symm]
  have hVar := crossover_bulk_countVariance_nonneg_of_factorialLimits μ N (θ 2) B hI hBulkMean hBulkSecond
  have hθ₂ := crossover_pairMultiplier_eq_one_of_palmDensities p q B (θ 2) C D
    hp hBound hLimit hJensen hA hB hVar
  refine crossover_allRankMultipliers_eq_one_of_stationary_center hν f hf hOne hr hSupport hMoment
    hCount hCenter N₀ hN₀ hNat μ N θ hN hI ?_ hCompare
  intro j hj
  interval_cases j <;> assumption

end NHBandPoisson
