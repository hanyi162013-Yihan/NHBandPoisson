module

public import NHBandPoisson.PoissonCenteredMarkThresholdMixing

/-! Frequencies of mark-count thresholds, and averages of each
fixed truncation, converge almost surely to their stationary means. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Topology ENNReal ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

set_option synthInstance.maxSize 1024

private def markCovarianceEnvelope (j : ℤ) : ℝ :=
  4*Real.exp (Real.pi/2)*Real.exp (-(Real.pi*|(j:ℝ)|/16))

private theorem summable_markCovarianceEnvelope : Summable markCovarianceEnvelope := by
  unfold markCovarianceEnvelope
  apply Summable.mul_left
  have h : Summable (fun j : ℕ ↦ Real.exp (-(Real.pi*(j:ℝ)/16))) := by
    convert (Real.summable_exp_nat_mul_iff.mpr (by linarith [Real.pi_pos] : -(Real.pi/16)<0)) using 1
    funext j
    congr 1
    ring
  apply summable_int_iff_summable_nat_and_neg.mpr
  have hAbs (j : ℕ) : |(j:ℝ)| = (j:ℝ) := abs_of_nonneg (Nat.cast_nonneg j)
  constructor <;> simpa only [Int.cast_natCast,Int.cast_neg,abs_neg,hAbs] using h

theorem ae_tendsto_centeredMarkThresholdFrequency {K : Set (ℂ × ℂ)} (hK : MeasurableSet K) (k : ℕ) :
    ∀ᵐ p ∂law, Tendsto (fun n ↦
        partialObservationSum (fun j ↦ unitCenteredMarkThresholdIndicator (j:ℝ) K k) n p/(n:ℝ))
      atTop (𝓝 (law.real {p | k < poissonUnitCenteredMarkCount 0 K p})) := by
  refine ae_tendsto_nonnegative_averages_of_summable_covariance law
    (fun j ↦ memLp_unitCenteredMarkThresholdIndicator (j:ℝ) hK k) ?_ ?_
    summable_markCovarianceEnvelope (fun j ↦ by unfold markCovarianceEnvelope; positivity) ?_
  · intro j
    apply ae_of_all
    intro p
    by_cases h : k < poissonUnitCenteredMarkCount (j:ℝ) K p <;> simp [unitCenteredMarkThresholdIndicator,h]
  · intro j
    change (∫ p, ({q | k < poissonUnitCenteredMarkCount (j:ℝ) K q}).indicator (1 : State → ℝ) p ∂law) = _
    rw [integral_indicator_one (measurableSet_unitCenteredMarkThreshold (j:ℝ) hK k)]
    change law.real (poissonUnitCenteredMarkCount (j:ℝ) K ⁻¹' Ioi k) =
      law.real (poissonUnitCenteredMarkCount 0 K ⁻¹' Ioi k)
    rw [measureReal_def,measureReal_def,← Measure.map_apply (measurable_poissonUnitCenteredMarkCount (j:ℝ) hK)
      MeasurableSet.of_discrete,map_law_poissonUnitCenteredMarkCount (j:ℝ) hK,
      Measure.map_apply (measurable_poissonUnitCenteredMarkCount 0 hK) MeasurableSet.of_discrete]
  · intro i j
    have he : dist (i:ℝ) (j:ℝ) = |(((i:ℤ)-(j:ℤ):ℤ):ℝ)| := by
      rw [Real.dist_eq,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    simpa only [markCovarianceEnvelope,he] using
      abs_covariance_unitCenteredMarkThresholdIndicator_le (i:ℝ) (j:ℝ) hK k k

def clippedUnitCenteredMarkCount (M : ℕ) (a : ℝ) (K : Set (ℂ × ℂ)) (p : State) : ℝ :=
  (min M (poissonUnitCenteredMarkCount a K p) : ℕ)

theorem measurable_clippedUnitCenteredMarkCount (M : ℕ) (a : ℝ) {K : Set (ℂ × ℂ)} (hK : MeasurableSet K) :
    Measurable (clippedUnitCenteredMarkCount M a K) :=
  (Measurable.of_discrete : Measurable (fun n : ℕ ↦ ((min M n : ℕ) : ℝ))).comp
    (measurable_poissonUnitCenteredMarkCount a hK)

theorem clippedUnitCenteredMarkCount_eq_sum (M : ℕ) (a : ℝ) (K : Set (ℂ × ℂ)) (p : State) :
    clippedUnitCenteredMarkCount M a K p = ∑ k ∈ Finset.range M, unitCenteredMarkThresholdIndicator a K k p := by
  classical
  have h : (Finset.range M).filter (fun k ↦ k < poissonUnitCenteredMarkCount a K p) =
      Finset.range (min M (poissonUnitCenteredMarkCount a K p)) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range,lt_min_iff]
  change ((min M (poissonUnitCenteredMarkCount a K p) : ℕ) : ℝ) = _
  simp_rw [unitCenteredMarkThresholdIndicator,indicator_apply,mem_ofPred_eq,← Finset.sum_filter]
  rw [h]
  simp

theorem ae_tendsto_clippedUnitCenteredMarkAverage {K : Set (ℂ × ℂ)} (hK : MeasurableSet K) :
    ∀ᵐ p ∂law, ∀ M : ℕ, Tendsto (fun n ↦
        partialObservationSum (fun j ↦ clippedUnitCenteredMarkCount M (j:ℝ) K) n p/(n:ℝ))
      atTop (𝓝 (∫ q, clippedUnitCenteredMarkCount M 0 K q ∂law)) := by
  filter_upwards [ae_all_iff.mpr (fun k ↦ ae_tendsto_centeredMarkThresholdFrequency hK k)] with p hp
  intro M
  have hMean : (∫ q, clippedUnitCenteredMarkCount M 0 K q ∂law) =
      ∑ k ∈ Finset.range M, law.real {q | k < poissonUnitCenteredMarkCount 0 K q} := by
    simp_rw [clippedUnitCenteredMarkCount_eq_sum]
    rw [integral_finsetSum (Finset.range M) (fun k _ ↦
      (memLp_unitCenteredMarkThresholdIndicator 0 hK k).integrable (by norm_num))]
    exact Finset.sum_congr rfl fun k _ ↦ integral_indicator_one (measurableSet_unitCenteredMarkThreshold 0 hK k)
  rw [hMean]
  refine (tendsto_finsetSum (Finset.range M) (fun k _ ↦ hp k)).congr fun n ↦ ?_
  simp only [partialObservationSum,clippedUnitCenteredMarkCount_eq_sum,← Finset.sum_div]
  rw [Finset.sum_comm]

theorem tendsto_integral_clippedUnitCenteredMarkCount {K : Set (ℂ × ℂ)} (hK : MeasurableSet K) :
    Tendsto (fun M ↦ ∫ q, clippedUnitCenteredMarkCount M 0 K q ∂law) atTop
      (𝓝 ((poissonCenteredSwitchMarkIntensity K).toReal)) := by
  let C (p : State) : ℝ := poissonUnitCenteredMarkCount 0 K p
  have hC : Measurable C := (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n:ℝ))).comp
    (measurable_poissonUnitCenteredMarkCount 0 hK)
  have hN : ∀ᵐ p ∂law, 0 ≤ C p := ae_of_all _ fun p ↦ Nat.cast_nonneg _
  have hInt : Integrable C law := by
    refine ⟨hC.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal hN]
    simp only [C,ENNReal.ofReal_natCast,lintegral_poissonUnitCenteredMarkCount 0 hK]
    exact measure_lt_top _ _
  have hE : (∫ p, C p ∂law) = (poissonCenteredSwitchMarkIntensity K).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae hN hC.aestronglyMeasurable]
    simp only [C,ENNReal.ofReal_natCast,lintegral_poissonUnitCenteredMarkCount 0 hK]
  rw [← hE]
  apply tendsto_integral_of_dominated_convergence C
    (fun M ↦ (measurable_clippedUnitCenteredMarkCount M 0 hK).aestronglyMeasurable) hInt
  · intro M
    apply ae_of_all
    intro p
    rw [clippedUnitCenteredMarkCount,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    change ((min M (poissonUnitCenteredMarkCount 0 K p) : ℕ) : ℝ) ≤
      (poissonUnitCenteredMarkCount 0 K p : ℝ)
    exact_mod_cast min_le_right M (poissonUnitCenteredMarkCount 0 K p)
  · apply ae_of_all
    intro p
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (poissonUnitCenteredMarkCount 0 K p)] with M hM
    rw [clippedUnitCenteredMarkCount,min_eq_right hM]

end NHBandPoisson.PlanarPoissonSample
