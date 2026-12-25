module

public import NHBandPoisson.CriticalRingMassIncrementBound
public import NHBandPoisson.CriticalRingMassQuadraticVariationExact
public import NHBandPoisson.CircleMassMeanIncrementEnergy
public import NHBandPoisson.AlmostSureUniformSquareMoment

/-! Fourth increment moments control the square moment of the mass
quadratic variation and yield its exact limit in expectation. -/

@[expose] public noncomputable section

open AddCircle Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem exists_uniform_integral_pathGridVariation_sq_le
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hComp : ∀ E : Set C(unitInterval, ℝ), MeasurableSet E →
      (R : Measure C(unitInterval, ℝ)).real E ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real E)) :
    ∃ M > (0:ℝ), ∀ n : ℕ, 0 < n → ∀ t : Fin (n+1) → unitInterval,
      (∀ i : Fin n, dist (t i.succ) (t i.castSucc) = (n:ℝ)⁻¹) →
      Integrable (fun f ↦ (pathGridVariation t f)^2) (R : Measure C(unitInterval, ℝ)) ∧
      (∫ f, (pathGridVariation t f)^2 ∂(R : Measure C(unitInterval, ℝ))) ≤ M := by
  obtain ⟨M,hM,h⟩ := exists_uniform_integral_abs_massIncrement_pow_le_of_reference_comparison
    4 ha hC R hComp
  refine ⟨M,hM,fun n hn t hDist ↦ ?_⟩
  let μ := (R : Measure C(unitInterval, ℝ))
  let N := (n:ℝ)
  let I (i : Fin n) (f : C(unitInterval, ℝ)) := (pathGridIncrements t f i)^4
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hI (i : Fin n) : Integrable (I i) μ ∧ (∫ f, I i f ∂μ) ≤ M*(N⁻¹)^2 := by
    have hi := h (t i.succ) (t i.castSucc)
    rw [hDist i] at hi
    have habs (x : ℝ) : |x|^4 = x^4 := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, pow_mul, sq_abs]
    have hs : (Real.sqrt (N⁻¹))^4 = (N⁻¹)^2 := by
      rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (by positivity)]
    simpa only [I,pathGridIncrements,habs,← hs,N] using hi
  have hDom : Integrable (fun f ↦ N*(∑ i, I i f)) μ :=
    (integrable_finsetSum _ (fun i _ ↦ (hI i).1)).const_mul _
  have hLe (f : C(unitInterval, ℝ)) : (pathGridVariation t f)^2 ≤ N*(∑ i, I i f) := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n ↦
      (pathGridIncrements t f i)^2)
    simpa only [pathGridVariation,I,N,Finset.card_univ,Fintype.card_fin,
      ← pow_mul] using h
  have hInt : Integrable (fun f ↦ (pathGridVariation t f)^2) μ := by
    refine hDom.mono' ((continuous_pathGridVariation t).fun_pow 2).aestronglyMeasurable
      (ae_of_all _ fun f ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hLe f
  refine ⟨hInt,(integral_mono hInt hDom hLe).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun i _ ↦ (hI i).1)]
  calc
    N * ∑ i, ∫ f, I i f ∂μ ≤ N * ∑ _ : Fin n, M*(N⁻¹)^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hI i).2) hN.le
    _ = M := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      change N*(N*(M*(N⁻¹)^2)) = M
      field_simp [hN.ne']

theorem exists_uniform_integral_unitDyadicQuadraticVariation_sq_le
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hComp : ∀ E : Set C(unitInterval, ℝ), MeasurableSet E →
      (R : Measure C(unitInterval, ℝ)).real E ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real E)) :
    ∃ M > (0:ℝ), ∀ m : ℕ,
      Integrable (fun f ↦ (unitDyadicQuadraticVariation m f)^2) (R : Measure C(unitInterval, ℝ)) ∧
      (∫ f, (unitDyadicQuadraticVariation m f)^2 ∂(R : Measure C(unitInterval, ℝ))) ≤ M := by
  obtain ⟨M,hM,h⟩ := exists_uniform_integral_pathGridVariation_sq_le ha hC R hComp
  refine ⟨M,hM,fun m ↦ h (2^m) (by positivity) (unitDyadicGrid m) ?_⟩
  intro i
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using dist_unitDyadicGrid_adjacent m i

theorem tendsto_integral_unitDyadicQuadraticVariation_exact
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hComp : ∀ E : Set C(unitInterval, ℝ), MeasurableSet E →
      (R : Measure C(unitInterval, ℝ)).real E ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real E)) :
    let μ := (R : Measure C(unitInterval, ℝ))
    Tendsto (fun m ↦ ∫ f, unitDyadicQuadraticVariation m f ∂μ) atTop
      (𝓝 ((3*a^2/2)*(∫ f, unitIntervalPathMean (f^2) ∂μ))) := by
  intro μ
  let F := unitDyadicQuadraticVariation
  let G (f : C(unitInterval, ℝ)) := (3*a^2/2)*unitIntervalPathMean (f^2)
  have hF (m : ℕ) : Continuous (F m) := continuous_unitDyadicQuadraticVariation m
  have hF₀ (m : ℕ) (f : C(unitInterval, ℝ)) : 0 ≤ F m f :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hG : Continuous G := (unitIntervalPathMean.continuous.comp (continuous_id.pow 2)).const_mul _
  have hG₀ (f : C(unitInterval, ℝ)) : 0 ≤ G f := by
    have h := unitIntervalPathMean_mono (f := 0) (g := f^2) (fun t ↦ sq_nonneg (f t))
    rw [map_zero] at h
    exact mul_nonneg (by positivity) h
  have hGInt : Integrable G μ := by
    simpa only [G,pow_one,unitIntervalMassStatistics] using
      (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hComp 1).2.1.const_mul (3*a^2/2)
  have hN := (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hComp 2).1
  obtain ⟨M,_,hM⟩ := exists_uniform_integral_unitDyadicQuadraticVariation_sq_le ha hC R hComp
  have hT : ∀ᵐ f ∂μ, Tendsto (fun m ↦ F m f) atTop (𝓝 (G f)) := by
    have ht := ae_tendsto_massQuadraticVariation_exact_of_absolutelyContinuous_normalizedBridge
      le_rfl zero_lt_one a μ (absolutelyContinuous_of_measureReal_le_sqrt hComp)
    simpa only [F,G,sub_zero,mul_one,show a^2/(2/3) = 3*a^2/2 by ring] using ht
  have h := tendsto_integral_of_ae_tendsto_of_uniform_square_bound μ
    (fun m ↦ (hF m).measurable) hG.measurable hF₀ hG₀
    (integrable_unitDyadicQuadraticVariation R hN) hGInt hT hM
  simpa only [F,G,integral_const_mul] using h

theorem tendsto_dyadic_ringMassCovarianceDrop_div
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
    Tendsto (fun m : ℕ ↦ ((K 0).re-(K ((((2:ℝ)^m)⁻¹ : ℝ):UnitAddCircle)).re)/((2:ℝ)^m)⁻¹)
      atTop (𝓝 ((3*a^2/4)*(1+(K 0).re))) := by
  intro K
  let μ := (R : Measure C(unitInterval, ℝ))
  let J (f : C(unitInterval, ℝ)) := unitIntervalPathMean (f^2)
  have hNI := (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hComp 2).1
  have hJI : Integrable J μ := by
    simpa only [J,pow_one,unitIntervalMassStatistics] using
      (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hComp 1).2.1
  have hMean := ae_unitIntervalPathMean_eq_one_of_ac_normalizedBridge a
    (absolutelyContinuous_of_measureReal_le_sqrt hComp)
  have hP := integral_participationGap_eq_ringMassProfileCovariance_zero R hNI hMean hMarginal
  change (∫ f, J f-1 ∂μ) = ringMassProfileCovariance μ 0 at hP
  rw [integral_sub hJI (integrable_const (1:ℝ)),integral_const,probReal_univ,one_smul] at hP
  have hZero := congrArg Complex.re (circleMassCovariancePath_map_ringPeriodicPath_eq R hNI hLoop 0)
  simp only [show ((0:unitInterval):ℝ) = 0 from rfl,AddCircle.coe_zero,Complex.ofReal_re] at hZero
  change (K 0).re = ringMassProfileCovariance μ 0 at hZero
  have he : (∫ f, J f ∂μ) = 1+(K 0).re := by linarith only [hP,hZero]
  have h := (tendsto_integral_unitDyadicQuadraticVariation_exact ha hC R hComp).const_mul (1/2)
  change Tendsto (fun m ↦ (1/2:ℝ)*(∫ f, unitDyadicQuadraticVariation m f ∂μ))
    atTop (𝓝 ((1/2:ℝ)*((3*a^2/2)*(∫ f, J f ∂μ)))) at h
  rw [he,show (1/2:ℝ)*((3*a^2/2)*(1+(K 0).re)) = (3*a^2/4)*(1+(K 0).re) by ring] at h
  refine h.congr fun m ↦ ?_
  rw [integral_unitDyadicQuadraticVariation_eq_covarianceDifference R hNI hLoop hStat]
  change (1/2:ℝ)*(2*(2:ℝ)^m*((K 0).re-(K ((((2:ℝ)^m)⁻¹ : ℝ):UnitAddCircle)).re)) =
    ((K 0).re-(K ((((2:ℝ)^m)⁻¹ : ℝ):UnitAddCircle)).re)/((2:ℝ)^m)⁻¹
  rw [div_inv_eq_mul]
  ring

theorem tendsto_dyadic_ringWindowMassCovarianceDrop_div_of_weakLimit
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
    Tendsto (fun j : ℕ ↦ ((K 0).re-(K ((((2:ℝ)^j)⁻¹ : ℝ):UnitAddCircle)).re)/((2:ℝ)^j)⁻¹)
      atTop (𝓝 ((3*ρ/4)*(1+(K 0).re))) := by
  have hLoop := ae_ringWindowScaledMassProbability_weakLimit_one_eq_zero m k left U hWeak
  have hStat := ringWindowScaledMassProbability_weakLimit_circleLaw_translate
    m k hk hK left U hU hBulk hCount hWeak
  have hMarginal : ∀ t : unitInterval, (R : Measure C(unitInterval, ℝ)).map (fun f ↦ f t) =
      (R : Measure C(unitInterval, ℝ)).map (fun f ↦ f 0) := by
    apply measure_map_eval_eq_of_circleEval_stationary R hLoop
    intro a
    simpa only [zero_add] using ringWindowScaledMassProbability_weakLimit_circleEval_shift
      m k hk hK left U hU hBulk hCount hWeak (fun _ : Unit ↦ (0:UnitAddCircle)) a
  simpa only [Real.sq_sqrt hρ.le] using tendsto_dyadic_ringMassCovarianceDrop_div
    (Real.sqrt_pos.mpr hρ) hC R hComp hLoop hStat hMarginal

end NHBandPoisson
