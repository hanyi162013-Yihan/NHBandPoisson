module

public import NHBandPoisson.CircleMassSpatialQuadraticVariation
public import NHBandPoisson.CriticalRingFourierBelowHalfOrder

/-! Stationarity and Fubini transfer the positive dyadic variation
to almost every grid origin. This excludes half-order Fourier
summability almost surely for the critical mass profiles. -/

@[expose] public noncomputable section

open AddCircle Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem ae_not_summable_circleMassFourierFrequencyEnergy_of_logVariation
    (R : ProbabilityMeasure C(unitInterval, ℝ)) {a : ℝ} (ha : 0 < a)
    (hAC : (R : Measure C(unitInterval, ℝ)) ≪ ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
      (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)))
    (hLoop : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0)
    (hStat : ∀ u : UnitAddCircle, (R.map ringPeriodicPath).map (circleMassTranslate u) = R.map ringPeriodicPath) :
    ∀ᵐ f ∂(R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ)),
      ¬ Summable (fun j : ℤ ↦ |(j:ℝ)| * ‖circleMassFourierCoordinate j f‖^2) := by
  let X := C(UnitAddCircle, ℝ)
  let S := R.map ringPeriodicPath
  let μ := (S : Measure X)
  let ν := haarAddCircle (T := 1)
  let V (m : ℕ) (p : X × UnitAddCircle) := circleMassGridVariation m p.1 p.2
  let F (m : ℕ) (f : X) := circleMassGridVariation m f 0
  let A : Set X := ⋃ n, sequenceLowerBoundSet F n
  let D : Set (X × UnitAddCircle) := ⋃ n, sequenceLowerBoundSet V n
  have hV (m : ℕ) : Continuous (V m) := continuous_circleMassGridVariation m
  have hF (m : ℕ) : Measurable (F m) :=
    ((hV m).comp (continuous_id.prodMk continuous_const)).measurable
  have hA : MeasurableSet A :=
    MeasurableSet.iUnion (measurableSet_sequenceLowerBoundSet hF)
  have hD : MeasurableSet D :=
    MeasurableSet.iUnion (measurableSet_sequenceLowerBoundSet fun m ↦ (hV m).measurable)
  have hZero : ∀ᵐ f ∂μ, f ∈ A := by
    unfold μ S
    rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff continuous_ringPeriodicPath.measurable.aemeasurable hA).mpr
    filter_upwards [hLoop,ae_mem_sequenceLowerBoundSet_unitDyadicQuadraticVariation R ha hAC] with f hf hLower
    obtain ⟨n,hn⟩ := hLower
    refine mem_iUnion.mpr ⟨n,?_⟩
    intro m hm
    change 1/((n:ℝ)+1) ≤ circleMassGridVariation m (ringPeriodicPath f) 0
    rw [circleMassGridVariation_ringPeriodicPath m hf]
    exact hn m hm
  have hShift (u : UnitAddCircle) : ∀ᵐ f ∂μ, (f,u) ∈ D := by
    let T := circleMassTranslate u
    have hMap : μ.map T = μ := congrArg ProbabilityMeasure.toMeasure (hStat u)
    have hZero' : ∀ᵐ f ∂μ.map T, f ∈ A := hMap.symm ▸ hZero
    have h := (ae_map_iff (continuous_circleMassTranslate u).measurable.aemeasurable hA).mp hZero'
    filter_upwards [h] with f hf
    obtain ⟨n,hn⟩ := mem_iUnion.mp hf
    refine mem_iUnion.mpr ⟨n,?_⟩
    intro m hm
    change 1/((n:ℝ)+1) ≤ circleMassGridVariation m f u
    rw [← circleMassGridVariation_translate m f u]
    exact hn m hm
  have hD' : MeasurableSet {p : X × UnitAddCircle | (p.1,p.2) ∈ D} := by
    simpa only [Prod.eta,ofPred_mem_eq] using hD
  have hAE : ∀ᵐ f ∂μ, ∀ᵐ u ∂ν, (f,u) ∈ D :=
    (Measure.ae_ae_comm (μ := μ) (ν := ν) (p := fun f u ↦ (f,u) ∈ D) hD').mpr (ae_of_all _ hShift)
  filter_upwards [hAE] with f hf
  change ∀ᵐ u ∂ν, (f,u) ∈ D at hf
  let G (m : ℕ) (u : UnitAddCircle) := circleMassGridVariation m f u
  have hG (m : ℕ) : Continuous (G m) := (hV m).comp (continuous_const.prodMk continuous_id)
  have hI (m : ℕ) : Integrable (G m) ν := (hG m).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : ∀ᵐ u ∂ν, ∃ n, u ∈ sequenceLowerBoundSet G n := by
    filter_upwards [hf] with u hu
    obtain ⟨n,hn⟩ := mem_iUnion.mp hu
    exact ⟨n,fun m hm ↦ hn m hm⟩
  obtain ⟨c,hc,hBound⟩ := exists_pos_eventually_integral_lower_of_ae_mem_sequenceLowerBoundSet ν
    (fun m ↦ (hG m).measurable) hI (fun m u ↦ circleMassGridVariation_nonneg m f u) he
  intro hSum
  exact (not_le_of_gt hc) (ge_of_tendsto (tendsto_integral_circleMassGridVariation_zero_of_frequency_summable f hSum) hBound)

theorem ae_not_summable_ringWindowMassFourierFrequencyEnergy_of_weakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop) (left : Bool)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R))
    {a C : ℝ} (ha : 0 < a)
    (hComp : ∀ V : Set C(unitInterval, ℝ), MeasurableSet V →
      (R : Measure C(unitInterval, ℝ)).real V ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real V)) :
    ∀ᵐ f ∂(R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ)),
      ¬ Summable (fun j : ℤ ↦ |(j:ℝ)| * ‖circleMassFourierCoordinate j f‖^2) :=
  ae_not_summable_circleMassFourierFrequencyEnergy_of_logVariation R ha
    (absolutelyContinuous_of_measureReal_le_sqrt hComp)
    (ae_ringWindowScaledMassProbability_weakLimit_one_eq_zero m k left U hWeak)
    (ringWindowScaledMassProbability_weakLimit_circleLaw_translate m k hk hK left U hU hBulk hCount hWeak)

private theorem frequencyWeight_rpow_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (j : ℤ) :
    |(j:ℝ)| ^ p ≤ |(j:ℝ)| ^ q := by
  by_cases hj : j = 0
  · simp [hj,Real.zero_rpow hp.ne',Real.zero_rpow (hp.trans_le hpq).ne']
  have hA : |(j:ℝ)| = (j.natAbs:ℝ) := by
    rw [← Int.cast_abs]
    simpa only [Int.cast_natCast] using (congrArg (fun z : ℤ ↦ (z:ℝ)) (Int.natCast_natAbs j)).symm
  apply Real.rpow_le_rpow_of_exponent_le _ hpq
  rw [hA]
  exact_mod_cast Nat.pos_of_ne_zero (mt Int.natAbs_eq_zero.mp hj)

theorem ae_summable_circleMassFourierFrequencyRpow_iff_lt_one
    (R : ProbabilityMeasure C(unitInterval, ℝ)) {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hComp : ∀ E : Set C(unitInterval, ℝ), MeasurableSet E →
      (R : Measure C(unitInterval, ℝ)).real E ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real E))
    (hLoop : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0)
    (hStat : ∀ u : UnitAddCircle, (R.map ringPeriodicPath).map (circleMassTranslate u) = R.map ringPeriodicPath) :
    ∀ᵐ f ∂(R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ)), ∀ p : ℝ, 0 ≤ p →
      (Summable (fun j : ℤ ↦ |(j:ℝ)| ^ p * ‖circleMassFourierCoordinate j f‖^2) ↔ p < 1) := by
  let S := R.map ringPeriodicPath
  let q (n : ℕ) : ℝ := 1-1/((n:ℝ)+2)
  have hq (n : ℕ) : 0 < q n ∧ q n < 1 := by
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have hd : 0 < (n:ℝ)+2 := by positivity
    have hlt : 1/((n:ℝ)+2) < 1 := (div_lt_one hd).mpr (by linarith)
    exact ⟨sub_pos.mpr hlt,sub_lt_self _ (by positivity)⟩
  have hN := (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hComp 2).1
  have hS := integrable_norm_pow_map_ringPeriodicPath R 2 hN
  have hAE : ∀ᵐ f ∂(S : Measure C(UnitAddCircle, ℝ)), ∀ n,
      Summable (fun j : ℤ ↦ |(j:ℝ)| ^ q n * ‖circleMassFourierCoordinate j f‖^2) :=
    ae_all_iff.mpr fun n ↦ ae_summable_circleMassFourierFrequencyRpow_of_expected_summable S hS
      (summable_circleMassFourierFrequencyRpow_of_reference_comparison R ha hC hComp hLoop hStat (hq n).1 (hq n).2)
  have hEndpoint := ae_not_summable_circleMassFourierFrequencyEnergy_of_logVariation R ha
    (absolutelyContinuous_of_measureReal_le_sqrt hComp) hLoop hStat
  filter_upwards [hAE,hEndpoint] with f hf hf'
  intro p hp
  constructor
  · intro h
    by_contra! hn
    apply hf'
    refine h.of_nonneg_of_le (fun j ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)) fun j ↦ ?_
    have hW := frequencyWeight_rpow_mono zero_lt_one hn j
    rw [Real.rpow_one] at hW
    exact mul_le_mul_of_nonneg_right hW (sq_nonneg _)
  · intro hp'
    by_cases h0 : p=0
    · simpa only [h0,Real.rpow_zero,one_mul] using (hasSum_sq_circleMassFourierCoordinate f).summable
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hp')
    have hle : p ≤ q n := by
      have h := (one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)+1)
        (by linarith : (n:ℝ)+1 ≤ (n:ℝ)+2)).trans hn.le
      dsimp [q]
      linarith only [h]
    exact (hf n).of_nonneg_of_le (fun j ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _))
      (fun j ↦ mul_le_mul_of_nonneg_right (frequencyWeight_rpow_mono (lt_of_le_of_ne hp (Ne.symm h0)) hle j)
        (sq_nonneg _))

end NHBandPoisson
