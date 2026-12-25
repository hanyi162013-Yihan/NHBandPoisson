module

public import NHBandPoisson.UniformGridMassVariation
public import NHBandPoisson.MassIncrementEnergyModulus
public import NHBandPoisson.ReciprocalGridSlope
public import NHBandPoisson.CriticalRingFourierHalfOrderDivergence

/-! The critical covariance has an exact one-sided slope at zero.
The expected variation on all regular grids determines the slope. -/

@[expose] public noncomputable section

open AddCircle Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_ringMassCovarianceDrop_div_nhdsGT
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hComp : ∀ E : Set C(unitInterval, ℝ), MeasurableSet E →
      (R : Measure C(unitInterval, ℝ)).real E ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real E))
    (hLoop : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0)
    (hStat : ∀ u : UnitAddCircle, (R.map ringPeriodicPath).map (circleMassTranslate u) = R.map ringPeriodicPath)
    (hMarginal : ∀ t : unitInterval, (R : Measure C(unitInterval, ℝ)).map (fun f ↦ f t) =
      (R : Measure C(unitInterval, ℝ)).map (fun f ↦ f 0)) :
    let K := circleMassCovariancePath (R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ))
    Tendsto (fun t : ℝ ↦ ((K 0).re-(K (t:UnitAddCircle)).re)/t)
      (𝓝[>] (0:ℝ)) (𝓝 ((3*a^2/4)*(1+(K 0).re))) := by
  intro K
  let μ := (R : Measure C(unitInterval, ℝ))
  let F (t : ℝ) := 2*((K 0).re-(K (t:UnitAddCircle)).re)
  let c := (3*a^2/2)*(∫ f, unitIntervalPathMean (f^2) ∂μ)
  have hN := (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hComp 2).1
  obtain ⟨M,hM,hBound,hMod⟩ := exists_uniform_unitIntervalMassIncrementEnergy_bounds ha hC R hComp
  have hRecip : Tendsto (fun n : ℕ ↦ F ((n:ℝ)⁻¹)/(n:ℝ)⁻¹) atTop (𝓝 c) := by
    refine (tendsto_integral_unitUniformGridVariation_exact ha hC R hComp).congr fun n ↦ ?_
    have h := integral_gridIncrementSquareSum_eq_covarianceDifference R hN hLoop hStat
      (unitUniformGrid n) (unitUniformGrid_adjacent_sub n)
    change (∫ f, unitUniformGridVariation n f ∂μ) =
      2*(n:ℝ)*((K 0).re-(K (((n:ℝ)⁻¹:ℝ):UnitAddCircle)).re) at h
    change (∫ f, unitUniformGridVariation n f ∂μ) = F ((n:ℝ)⁻¹)/(n:ℝ)⁻¹
    rw [h,div_inv_eq_mul]
    unfold F
    ring
  have he (t : unitInterval) : F (t:ℝ) = unitIntervalMassIncrementEnergy μ t :=
    (integral_unitIntervalMassIncrementSq_eq_covarianceDifference R hN hLoop hStat t).symm
  have hF₀ (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ F x ∧ F x ≤ M*x := by
    let t : unitInterval := ⟨x,hx⟩
    change 0 ≤ F (t:ℝ) ∧ F (t:ℝ) ≤ M*(t:ℝ)
    rw [he]
    exact hBound t
  have hFMod (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
      |F x-F y| ≤ 2*M*Real.sqrt (y-x)*Real.sqrt y := by
    let s : unitInterval := ⟨x,⟨hx,hxy.trans hy⟩⟩
    let t : unitInterval := ⟨y,⟨hx.trans hxy,hy⟩⟩
    change |F (s:ℝ)-F (t:ℝ)| ≤ 2*M*Real.sqrt ((t:ℝ)-s)*Real.sqrt (t:ℝ)
    rw [he,he]
    exact hMod s t hxy
  have hFull := tendsto_slope_nhdsGT_of_reciprocal_grid F hM.le hF₀ hFMod hRecip
  let D (t : ℝ) := ((K 0).re-(K (t:UnitAddCircle)).re)/t
  have hT : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 ((1/2:ℝ)*c)) := by
    refine (hFull.const_mul (1/2)).congr fun t ↦ ?_
    dsimp [D,F]
    ring
  let w (m : ℕ) := ((2:ℝ)^m)⁻¹
  have hW : Tendsto w atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).inv_tendsto_atTop,
      Eventually.of_forall fun m ↦ by
        change 0 < w m
        dsimp [w]
        positivity⟩
  have hD := tendsto_dyadic_ringMassCovarianceDrop_div ha hC R hComp hLoop hStat hMarginal
  have hConst : (1/2:ℝ)*c = (3*a^2/4)*(1+(K 0).re) :=
    tendsto_nhds_unique (hT.comp hW) hD
  rw [hConst] at hT
  exact hT

theorem tendsto_ringMassCovarianceDrop_div_abs_nhdsNE
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hComp : ∀ E : Set C(unitInterval, ℝ), MeasurableSet E →
      (R : Measure C(unitInterval, ℝ)).real E ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real E))
    (hLoop : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0)
    (hStat : ∀ u : UnitAddCircle, (R.map ringPeriodicPath).map (circleMassTranslate u) = R.map ringPeriodicPath)
    (hMarginal : ∀ t : unitInterval, (R : Measure C(unitInterval, ℝ)).map (fun f ↦ f t) =
      (R : Measure C(unitInterval, ℝ)).map (fun f ↦ f 0)) :
    let K := circleMassCovariancePath (R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ))
    Tendsto (fun t : ℝ ↦ ((K 0).re-(K (t:UnitAddCircle)).re)/|t|)
      (𝓝[≠] (0:ℝ)) (𝓝 ((3*a^2/4)*(1+(K 0).re))) := by
  intro K
  let D (t : ℝ) := (K 0).re-(K (t:UnitAddCircle)).re
  have hN := (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hComp 2).1
  have hSeries := hasSum_circleMassCovariancePath_fourierSeries (R.map ringPeriodicPath)
    (integrable_norm_pow_map_ringPeriodicPath R 2 hN) hStat
  have hEven (t : ℝ) : D (-t) = D t := by
    have hp := hasSum_fourier_covarianceDrop_cos hSeries t
    have hn := hasSum_fourier_covarianceDrop_cos hSeries (-t)
    simp only [mul_neg,Real.cos_neg] at hn
    exact hn.unique hp
  have hAbs : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [abs_zero] using (continuous_abs.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)) (a := (0:ℝ))] with t ht
    exact abs_pos.mpr (by simpa only [mem_compl_iff,mem_singleton_iff] using ht)
  have h := (tendsto_ringMassCovarianceDrop_div_nhdsGT ha hC R hComp hLoop hStat hMarginal).comp hAbs
  refine h.congr fun t ↦ ?_
  change D |t|/|t| = D t/|t|
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · nth_rw 1 [abs_of_nonpos ht]
    rw [hEven]

theorem tendsto_ringWindowMassCovarianceDrop_div_nhdsGT_of_weakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop) (left : Bool)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R))
    {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 < C)
    (hComp : ∀ E : Set C(unitInterval, ℝ), MeasurableSet E →
      (R : Measure C(unitInterval, ℝ)).real E ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath (Real.sqrt ρ)) : Measure C(unitInterval, ℝ)).real E)) :
    let K := circleMassCovariancePath (R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ))
    Tendsto (fun t : ℝ ↦ ((K 0).re-(K (t:UnitAddCircle)).re)/t)
      (𝓝[>] (0:ℝ)) (𝓝 ((3*ρ/4)*(1+(K 0).re))) := by
  have hLoop := ae_ringWindowScaledMassProbability_weakLimit_one_eq_zero m k left U hWeak
  have hStat := ringWindowScaledMassProbability_weakLimit_circleLaw_translate
    m k hk hK left U hU hBulk hCount hWeak
  have hMarginal : ∀ t : unitInterval, (R : Measure C(unitInterval, ℝ)).map (fun f ↦ f t) =
      (R : Measure C(unitInterval, ℝ)).map (fun f ↦ f 0) := by
    apply measure_map_eval_eq_of_circleEval_stationary R hLoop
    intro a
    simpa only [zero_add] using ringWindowScaledMassProbability_weakLimit_circleEval_shift
      m k hk hK left U hU hBulk hCount hWeak (fun _ : Unit ↦ (0:UnitAddCircle)) a
  simpa only [Real.sq_sqrt hρ.le] using tendsto_ringMassCovarianceDrop_div_nhdsGT
    (Real.sqrt_pos.mpr hρ) hC R hComp hLoop hStat hMarginal

end NHBandPoisson
