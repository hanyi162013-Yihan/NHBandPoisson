module

public import NHBandPoisson.SphericalEntropyLinearization

/-! The entropy deficit of complex spherical coordinate shares has
asymptotically Gaussian fluctuations at the square-root width scale. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

def clippedExponentialMean {W : ℕ} (x : Fin W → ℝ) : ℝ :=
  max (powerAverage 1 x) (1 / 2)

theorem measurable_clippedExponentialMean (W : ℕ) :
    Measurable (clippedExponentialMean (W := W)) :=
  (measurable_powerAverage W 1).max measurable_const

def exponentialEntropyRemainder (W : ℕ) (x : Fin W → ℝ) : ℝ :=
  Real.sqrt W * entropyNormalizationRemainder (clippedExponentialMean x)

theorem measurable_exponentialEntropyRemainder (W : ℕ) :
    Measurable (exponentialEntropyRemainder W) := by
  have hA := measurable_clippedExponentialMean W
  exact (((hA.sub_const 1).div hA).sub (Real.measurable_log.comp hA)).const_mul _

theorem abs_exponentialEntropyRemainder_le {W : ℕ} (x : Fin W → ℝ)
    (hx : (1 / 2 : ℝ) ≤ powerAverage 1 x) :
    |exponentialEntropyRemainder W x| ≤ 2 * exponentialParticipationRemainder W x := by
  have hA : 0 < powerAverage 1 x := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hx
  unfold exponentialEntropyRemainder clippedExponentialMean exponentialParticipationRemainder
  rw [max_eq_left hx, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt W * ((powerAverage 1 x - 1) ^ 2 / powerAverage 1 x) :=
      mul_le_mul_of_nonneg_left (abs_entropyNormalizationRemainder_le hA) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt W * (2 * (powerAverage 1 x - 1) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply (div_le_iff₀ hA).mpr
      nlinarith [mul_nonneg (sq_nonneg (powerAverage 1 x - 1)) (sub_nonneg.mpr hx)]
    _ = _ := by ring

theorem tendsto_real_entropyRemainderVector_far (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun W : ℕ ↦ (unitExpSample W).real {x |
      ε < dist (powerAverage 1 x, exponentialEntropyRemainder W x) ((1, 0) : ℝ × ℝ)})
      atTop (𝓝 0) := by
  let d := min (1 / 4 : ℝ) (ε / 2)
  have hd : 0 < d := lt_min (by norm_num) (half_pos hε)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun W ↦ ?_)
    (tendsto_real_participationRemainderVector_far d hd)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  change ε < dist (powerAverage 1 x, exponentialEntropyRemainder W x) ((1, 0) : ℝ × ℝ) at hx
  by_contra hOutside
  have hNear : dist (powerAverage 1 x, exponentialParticipationRemainder W x) ((1, 0) : ℝ × ℝ) ≤ d :=
    le_of_not_gt hOutside
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, sub_zero] at hNear
  have hA : (1 / 2 : ℝ) ≤ powerAverage 1 x := by
    have hMin : d ≤ 1 / 4 := min_le_left _ _
    linarith [(abs_le.mp hNear.1).1]
  have hAerr : |powerAverage 1 x - 1| ≤ ε := hNear.1.trans ((min_le_right _ _).trans (by linarith))
  have hRem : |exponentialEntropyRemainder W x| ≤ ε := by
    have hSmall := (le_abs_self (exponentialParticipationRemainder W x)).trans hNear.2
    have hd₂ : 2 * d ≤ ε := by linarith [min_le_right (1 / 4 : ℝ) (ε / 2)]
    exact (abs_exponentialEntropyRemainder_le x hA).trans
      ((mul_le_mul_of_nonneg_left hSmall (by norm_num)).trans hd₂)
  have hBound : dist (powerAverage 1 x, exponentialEntropyRemainder W x) ((1, 0) : ℝ × ℝ) ≤ ε := by
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, sub_zero]
    exact ⟨hAerr, hRem⟩
  exact (not_lt_of_ge hBound) hx

def sphericalEntropyFluctuationLaw (W : ℕ) : ProbabilityMeasure ℝ :=
  observationLaw (sphericalCoordinateShareLaw W) (continuous_sphericalEntropyFluctuation W).measurable

set_option maxHeartbeats 1600000 in
theorem tendsto_sphericalEntropyFluctuationLaw :
    Tendsto sphericalEntropyFluctuationLaw atTop (𝓝 sphericalEntropyGaussianLaw) := by
  let F := unitExpScoreLinearFluctuation exponentialEntropyScore
  let R (W : ℕ) (x : Fin W → ℝ) := (powerAverage 1 x, exponentialEntropyRemainder W x)
  have hF W : Measurable (F W) := (continuous_unitExpScoreLinearFluctuation continuous_exponentialEntropyScore W).measurable
  have hR W : Measurable (R W) := (measurable_powerAverage W 1).prodMk (measurable_exponentialEntropyRemainder W)
  let c : ℝ × ℝ := (1, 0)
  let J (y : ℝ) := (y, c)
  have hJ : Continuous J := continuous_id.prodMk continuous_const
  have hPair : Tendsto (fun W ↦ observationLaw (unitExpSample W) ((hF W).prodMk (hR W))) atTop
      (𝓝 (sphericalEntropyGaussianLaw.map J)) :=
    tendsto_pairObservationLaw_of_constant_second unitExpSample hF hR sphericalEntropyGaussianLaw c
      tendsto_exponentialEntropyLinearFluctuationLaw tendsto_real_entropyRemainderVector_far
  let T (q : ℝ × (ℝ × ℝ)) : ℝ := q.1 / max q.2.1 (1 / 2 : ℝ) + q.2.2
  have hT : Continuous T :=
    (continuous_fst.div ((continuous_fst.comp continuous_snd).max continuous_const) (fun _ ↦
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _)).ne')).add (continuous_snd.comp continuous_snd)
  let A (W : ℕ) (x : Fin W → ℝ) := T (F W x, R W x)
  have hA W : Measurable (A W) := hT.measurable.comp ((hF W).prodMk (hR W))
  have hALaw W : (observationLaw (unitExpSample W) ((hF W).prodMk (hR W))).map T =
      observationLaw (unitExpSample W) (hA W) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map hT.measurable ((hF W).prodMk (hR W))
  have hTar : (sphericalEntropyGaussianLaw.map J).map T = sphericalEntropyGaussianLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    change (((sphericalEntropyGaussianLaw : Measure ℝ).map J).map T) = _
    rw [Measure.map_map hT.measurable hJ.measurable, show T ∘ J = id by
      funext x
      simp only [T, J, c, Function.comp_apply, id_eq,
        max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1), div_one, add_zero],
      Measure.map_id]
  have hWeak : Tendsto (fun W ↦ observationLaw (unitExpSample W) (hA W)) atTop (𝓝 sphericalEntropyGaussianLaw) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hPair hT
    simpa only [hALaw, hTar] using h
  let G (W : ℕ) := sphericalEntropyFluctuation W ∘ normalizeCoordinateWeights
  have hG W : Measurable (G W) :=
    (continuous_sphericalEntropyFluctuation W).measurable.comp (measurable_normalizeCoordinateWeights W)
  have hFar (ε : ℝ) (hε : 0 < ε) : Tendsto (fun W ↦ (unitExpSample W).real
      {x | ε < dist (A W x) (G W x)}) atTop (𝓝 0) := by
    have hRemainder := tendsto_real_participationRemainderVector_far (1 / 4) (by norm_num)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hRemainder
    filter_upwards [eventually_ge_atTop 1] with W hW
    apply measureReal_mono _ (measure_ne_top _ _)
    intro x hx
    have hLow : powerAverage 1 x < 1 / 2 := by
      by_contra hn
      have hHigh : 1 / 2 ≤ powerAverage 1 x := le_of_not_gt hn
      have hEq : A W x = G W x := by
        change F W x / max (powerAverage 1 x) (1 / 2) + exponentialEntropyRemainder W x =
          sphericalEntropyFluctuation W (normalizeCoordinateWeights x)
        rw [exponentialEntropyRemainder, clippedExponentialMean, max_eq_left hHigh]
        exact (sphericalEntropyFluctuation_of_exponential hW x ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hHigh)).symm
      exact (not_lt_of_ge hε.le) (by simpa only [Set.mem_ofPred_eq, hEq, dist_self] using hx)
    change (1 / 4 : ℝ) < dist (powerAverage 1 x, exponentialParticipationRemainder W x) ((1, 0) : ℝ × ℝ)
    rw [Prod.dist_eq, lt_max_iff, Real.dist_eq]
    exact Or.inl (by rw [abs_of_nonpos (by linarith : powerAverage 1 x - 1 ≤ 0)]; linarith)
  have h := tendsto_observationLaw_of_dist_tendsto_zero unitExpSample hA hG hWeak hFar
  have hMap W : observationLaw (unitExpSample W) (hG W) = sphericalEntropyFluctuationLaw W := by
    apply ProbabilityMeasure.toMeasure_injective
    change (unitExpSample W).map (sphericalEntropyFluctuation W ∘ normalizeCoordinateWeights) =
      (sphericalCoordinateShareLaw W).map (sphericalEntropyFluctuation W)
    rw [← Measure.map_map (continuous_sphericalEntropyFluctuation W).measurable
      (measurable_normalizeCoordinateWeights W), sphericalCoordinateShareLaw_eq_map_unitExpSample]
  simpa only [hMap] using h

end NHBandPoisson
