module

public import NHBandPoisson.EntropyPowerGaussianLaw
public import NHBandPoisson.SphericalPowerMomentFluctuations

/-! Joint entropy and power fluctuations of a single complex spherical
block. All coordinates share the same sample mean before normalization. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

def entropyPowerRemainders (W : ℕ) (x : Fin W → ℝ) : ℝ × (ℝ × ℝ) :=
  (powerAverage 1 x, exponentialParticipationRemainder W x, exponentialEntropyRemainder W x)

theorem measurable_entropyPowerRemainders (W : ℕ) :
    Measurable (entropyPowerRemainders W) :=
  (measurable_powerAverage W 1).prodMk
    ((measurable_exponentialParticipationRemainder W).prodMk (measurable_exponentialEntropyRemainder W))

theorem tendsto_real_entropyPowerRemainders_far (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun W : ℕ ↦ (unitExpSample W).real
      {x | ε < dist (entropyPowerRemainders W x) ((1, 0, 0) : ℝ × (ℝ × ℝ))}) atTop (𝓝 0) := by
  let d := min (1 / 4 : ℝ) (ε / 2)
  have hd : 0 < d := lt_min (by norm_num) (half_pos hε)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun W ↦ ?_)
    (tendsto_real_participationRemainderVector_far d hd)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  change ε < dist (entropyPowerRemainders W x) ((1, 0, 0) : ℝ × (ℝ × ℝ)) at hx
  by_contra hOutside
  have hNear : dist (powerAverage 1 x, exponentialParticipationRemainder W x) ((1, 0) : ℝ × ℝ) ≤ d :=
    le_of_not_gt hOutside
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, sub_zero] at hNear
  have hA : (1 / 2 : ℝ) ≤ powerAverage 1 x := by
    have hMin : d ≤ 1 / 4 := min_le_left _ _
    linarith [(abs_le.mp hNear.1).1]
  have hMin : d ≤ ε / 2 := min_le_right _ _
  have hD : d ≤ ε := by linarith
  have hRem : |exponentialEntropyRemainder W x| ≤ ε := by
    have hSmall := (le_abs_self (exponentialParticipationRemainder W x)).trans hNear.2
    exact (abs_exponentialEntropyRemainder_le x hA).trans (by linarith)
  simp only [entropyPowerRemainders, Prod.dist_eq, Real.dist_eq, sub_zero, lt_max_iff] at hx
  exact hx.elim (not_lt_of_ge (hNear.1.trans hD)) fun h ↦
    h.elim (not_lt_of_ge (hNear.2.trans hD)) (not_lt_of_ge hRem)

variable {I : Type*}

def sphericalEntropyPowerFluctuation (p : I → ℕ) (W : ℕ) (u : Fin W → ℝ) :
    EuclideanSpace ℝ (Option I) :=
  WithLp.toLp 2 (fun
    | none => sphericalEntropyFluctuation W u
    | some i => sphericalPowerMomentFluctuation p W u i)

theorem continuous_sphericalEntropyPowerFluctuation (p : I → ℕ) (W : ℕ) :
    Continuous (sphericalEntropyPowerFluctuation p W) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Option I ↦ ℝ)).comp
  apply continuous_pi
  intro i
  cases i with
  | none => exact continuous_sphericalEntropyFluctuation W
  | some i =>
    exact (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).comp
      (continuous_sphericalPowerMomentFluctuation p W)

variable [Fintype I]

def sphericalEntropyPowerFluctuationLaw (p : I → ℕ) (W : ℕ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Option I)) :=
  observationLaw (sphericalCoordinateShareLaw W)
    (continuous_sphericalEntropyPowerFluctuation p W).measurable

set_option maxHeartbeats 2000000 in
theorem tendsto_sphericalEntropyPowerFluctuationLaw [DecidableEq I] (p : I → ℕ) :
    Tendsto (sphericalEntropyPowerFluctuationLaw p) atTop (𝓝 (sphericalEntropyPowerGaussianLaw p)) := by
  let F := exponentialScoreLinearFluctuation (exponentialEntropyPowerScore p)
  let R := entropyPowerRemainders
  have hF W : Measurable (F W) := (continuous_exponentialScoreLinearFluctuation
    (continuous_exponentialEntropyPowerScore p) W).measurable
  have hR W : Measurable (R W) := measurable_entropyPowerRemainders W
  let σ := sphericalEntropyPowerGaussianLaw p
  let c : ℝ × (ℝ × ℝ) := (1, 0, 0)
  let J (y : EuclideanSpace ℝ (Option I)) := (y, c)
  have hJ : Continuous J := continuous_id.prodMk continuous_const
  have hPair : Tendsto (fun W ↦ observationLaw (unitExpSample W) ((hF W).prodMk (hR W)))
      atTop (𝓝 (σ.map J)) :=
    tendsto_pairObservationLaw_of_constant_second unitExpSample hF hR σ c
      (tendsto_exponentialEntropyPowerLinearFluctuationLaw p) tendsto_real_entropyPowerRemainders_far
  let T (q : EuclideanSpace ℝ (Option I) × (ℝ × (ℝ × ℝ))) : EuclideanSpace ℝ (Option I) :=
    WithLp.toLp 2 (fun
      | none => q.1 none / max q.2.1 (1 / 2 : ℝ) + q.2.2.2
      | some i => (q.1 (some i) - ((p i).factorial : ℝ) *
          powerNormalizationRemainder (p i) q.2.1 * q.2.2.1) / (max q.2.1 (1 / 2 : ℝ)) ^ p i)
  have hT : Continuous T := by
    let E := EuclideanSpace ℝ (Option I) × (ℝ × (ℝ × ℝ))
    have hAvg : Continuous (fun q : E ↦ q.2.1) := continuous_fst.comp continuous_snd
    have hP : Continuous (fun q : E ↦ q.2.2.1) := continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hE : Continuous (fun q : E ↦ q.2.2.2) := continuous_snd.comp (continuous_snd.comp continuous_snd)
    have hD : Continuous (fun q : E ↦ max q.2.1 (1 / 2 : ℝ)) := hAvg.max continuous_const
    have hD₀ (q : E) : max q.2.1 (1 / 2 : ℝ) ≠ 0 :=
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _)).ne'
    have hi (i : Option I) : Continuous (fun q : E ↦ q.1 i) :=
      (PiLp.continuous_apply 2 (fun _ : Option I ↦ ℝ) i).comp continuous_fst
    apply (PiLp.continuous_toLp 2 (fun _ : Option I ↦ ℝ)).comp
    apply continuous_pi
    intro i
    cases i with
    | none => exact ((hi none).div hD hD₀).add hE
    | some i => exact ((hi (some i)).sub (((continuous_powerNormalizationRemainder (p i)).comp
        hAvg).const_mul _ |>.mul hP)).div (hD.pow _) (fun q ↦ pow_ne_zero _ (hD₀ q))
  let A (W : ℕ) (x : Fin W → ℝ) := T (F W x, R W x)
  have hA W : Measurable (A W) := hT.measurable.comp ((hF W).prodMk (hR W))
  have hALaw W : (observationLaw (unitExpSample W) ((hF W).prodMk (hR W))).map T =
      observationLaw (unitExpSample W) (hA W) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map hT.measurable ((hF W).prodMk (hR W))
  have hTar : (σ.map J).map T = σ := by
    apply ProbabilityMeasure.toMeasure_injective
    change (((σ : Measure (EuclideanSpace ℝ (Option I))).map J).map T) = _
    rw [Measure.map_map hT.measurable hJ.measurable, show T ∘ J = id by
      funext x
      apply (WithLp.ext_iff 2).mpr
      funext i
      cases i <;> simp only [Function.comp_apply, id_eq, T, J, c, WithLp.ofLp_toLp,
        max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1), one_pow, mul_zero, sub_zero, div_one, add_zero],
      Measure.map_id]
  have hWeak : Tendsto (fun W ↦ observationLaw (unitExpSample W) (hA W)) atTop (𝓝 σ) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hPair hT
    simpa only [hALaw, hTar] using h
  let G (W : ℕ) := sphericalEntropyPowerFluctuation p W ∘ normalizeCoordinateWeights
  have hG W : Measurable (G W) := (continuous_sphericalEntropyPowerFluctuation p W).measurable.comp
    (measurable_normalizeCoordinateWeights W)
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
      have hPos : 0 < powerAverage 1 x := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hHigh
      have hEq : A W x = G W x := by
        apply (WithLp.ext_iff 2).mpr
        funext i
        cases i with
        | none =>
          change unitExpScoreLinearFluctuation exponentialEntropyScore W x /
            max (powerAverage 1 x) (1 / 2 : ℝ) + exponentialEntropyRemainder W x =
              sphericalEntropyFluctuation W (normalizeCoordinateWeights x)
          rw [exponentialEntropyRemainder, clippedExponentialMean, max_eq_left hHigh]
          exact (sphericalEntropyFluctuation_of_exponential hW x hPos).symm
        | some i =>
          change (exponentialPowerLinearFluctuation p W x i - ((p i).factorial : ℝ) *
            powerNormalizationRemainder (p i) (powerAverage 1 x) * exponentialParticipationRemainder W x) /
              (max (powerAverage 1 x) (1 / 2 : ℝ)) ^ p i =
            sphericalPowerMomentFluctuation p W (normalizeCoordinateWeights x) i
          rw [max_eq_left hHigh]
          exact (sphericalPowerMomentFluctuation_of_exponential hW p x hPos i).symm
      exact (not_lt_of_ge hε.le) (by simpa [hEq] using hx)
    change (1 / 4 : ℝ) < dist (powerAverage 1 x, exponentialParticipationRemainder W x) ((1, 0) : ℝ × ℝ)
    rw [Prod.dist_eq, lt_max_iff, Real.dist_eq]
    exact Or.inl (by rw [abs_of_nonpos (by linarith : powerAverage 1 x - 1 ≤ 0)]; linarith)
  have h := tendsto_observationLaw_of_dist_tendsto_zero unitExpSample hA hG hWeak hFar
  have hMap W : observationLaw (unitExpSample W) (hG W) = sphericalEntropyPowerFluctuationLaw p W := by
    apply ProbabilityMeasure.toMeasure_injective
    change (unitExpSample W).map (sphericalEntropyPowerFluctuation p W ∘ normalizeCoordinateWeights) =
      (sphericalCoordinateShareLaw W).map (sphericalEntropyPowerFluctuation p W)
    rw [← Measure.map_map (continuous_sphericalEntropyPowerFluctuation p W).measurable
      (measurable_normalizeCoordinateWeights W), sphericalCoordinateShareLaw_eq_map_unitExpSample]
  simpa only [hMap] using h

end NHBandPoisson
