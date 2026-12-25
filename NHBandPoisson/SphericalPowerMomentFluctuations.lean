module

public import NHBandPoisson.ExponentialPowerScoreCLT
public import NHBandPoisson.SphericalParticipationFluctuation

/-! Joint fluctuations of finitely many normalized power moments of a
single complex spherical block direction. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric
open scoped Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

def powerNormalizationRemainder : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, a => a * powerNormalizationRemainder k a + (k : ℝ)

theorem continuous_powerNormalizationRemainder (k : ℕ) : Continuous (powerNormalizationRemainder k) := by
  induction k with
  | zero => exact continuous_const
  | succ k h => exact (continuous_id.mul h).add continuous_const

theorem powerNormalizationRemainder_identity (k : ℕ) (a : ℝ) :
    a ^ k - 1 - (k : ℝ) * (a - 1) = (a - 1) ^ 2 * powerNormalizationRemainder k a := by
  induction k with
  | zero => simp [powerNormalizationRemainder]
  | succ k h =>
    rw [pow_succ, Nat.cast_succ, powerNormalizationRemainder]
    calc
      _ = a * (a ^ k - 1 - (k : ℝ) * (a - 1)) + (a - 1) ^ 2 * (k : ℝ) := by ring
      _ = _ := by rw [h]; ring

def sphericalPowerMoment {W : ℕ} (k : ℕ) (u : Fin W → ℝ) : ℝ :=
  powerAverage k (fun j ↦ (W : ℝ) * u j)

theorem continuous_sphericalPowerMoment (W k : ℕ) :
    Continuous (sphericalPowerMoment (W := W) k) := by
  have h (j : Fin W) : Continuous (fun u : Fin W → ℝ ↦ (W : ℝ) * u j) :=
    continuous_const.mul (continuous_apply j : Continuous (fun u : Fin W → ℝ ↦ u j))
  exact (continuous_finsetSum _ fun j _ ↦ (h j).pow k).div_const (W : ℝ)

def sphericalPowerMomentFluctuation (p : I → ℕ) (W : ℕ) (u : Fin W → ℝ) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i ↦ Real.sqrt W * (sphericalPowerMoment (p i) u - ((p i).factorial : ℝ)))

omit [Fintype I] in
theorem continuous_sphericalPowerMomentFluctuation (p : I → ℕ) (W : ℕ) :
    Continuous (sphericalPowerMomentFluctuation p W) :=
  (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).comp (continuous_pi fun i ↦
    ((continuous_sphericalPowerMoment W (p i)).sub continuous_const).const_mul _)

def sphericalPowerMomentFluctuationLaw (p : I → ℕ) (W : ℕ) :
    ProbabilityMeasure (EuclideanSpace ℝ I) :=
  observationLaw (sphericalCoordinateShareLaw W) (continuous_sphericalPowerMomentFluctuation p W).measurable

theorem sphericalPowerMoment_of_normalize {W : ℕ} (hW : 0 < W) (k : ℕ) (x : Fin W → ℝ)
    (hA : 0 < powerAverage 1 x) :
    sphericalPowerMoment k (normalizeCoordinateWeights x) =
      powerAverage k x / (powerAverage 1 x) ^ k := by
  let S := ∑ j : Fin W, x j
  let a := powerAverage 1 x
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have ha : a = S / W := by simp [a, S, powerAverage]
  have hS : 0 < S := (div_pos_iff_of_pos_right hW').mp (ha ▸ hA)
  have hJ (j : Fin W) : (W : ℝ) * normalizeCoordinateWeights x j = x j / a := by
    change (W : ℝ) * (x j / S) = x j / a
    rw [ha]
    field_simp
  unfold sphericalPowerMoment
  simp_rw [hJ]
  change (∑ j : Fin W, (x j / a) ^ k) / W = ((∑ j : Fin W, (x j) ^ k) / W) / a ^ k
  simp_rw [div_pow, ← Finset.sum_div, div_div]
  rw [mul_comm (W : ℝ) (a ^ k)]

omit [Fintype I] in
theorem exponentialPowerLinearFluctuation_apply {W : ℕ} (hW : 0 < W) (p : I → ℕ)
    (x : Fin W → ℝ) (i : I) :
    exponentialPowerLinearFluctuation p W x i =
      Real.sqrt W * (powerAverage (p i) x - ((p i).factorial : ℝ) -
        ((p i : ℕ) : ℝ) * ((p i).factorial : ℝ) * (powerAverage 1 x - 1)) := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hSqrt : Real.sqrt (W : ℝ) ≠ 0 := (Real.sqrt_pos.2 hW').ne'
  have hScale : (Real.sqrt (W : ℝ))⁻¹ = Real.sqrt W / (W : ℝ) := by
    apply (eq_div_iff hW'.ne').mpr
    calc
      _ = (Real.sqrt (W : ℝ))⁻¹ * (Real.sqrt (W : ℝ)) ^ 2 :=
        congrArg ((Real.sqrt (W : ℝ))⁻¹ * ·) (Real.sq_sqrt hW'.le).symm
      _ = _ := by field_simp
  change (Real.sqrt W)⁻¹ * (∑ j, exponentialPowerScore (p i) (x j)) = _
  unfold exponentialPowerScore centeredExponentialPower powerAverage
  simp only [pow_one, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [hScale]
  field_simp

theorem sphericalPowerMomentFluctuation_of_exponential {W : ℕ} (hW : 0 < W)
    (p : I → ℕ) (x : Fin W → ℝ) (hA : 0 < powerAverage 1 x) (i : I) :
    sphericalPowerMomentFluctuation p W (normalizeCoordinateWeights x) i =
      (exponentialPowerLinearFluctuation p W x i -
        ((p i).factorial : ℝ) * powerNormalizationRemainder (p i) (powerAverage 1 x) *
          exponentialParticipationRemainder W x) / (powerAverage 1 x) ^ p i := by
  let k := p i
  let A := powerAverage 1 x
  let B := powerAverage k x
  let F := ((k.factorial : ℕ) : ℝ)
  change Real.sqrt W * (sphericalPowerMoment k (normalizeCoordinateWeights x) - F) =
    (exponentialPowerLinearFluctuation p W x i - F * powerNormalizationRemainder k A *
      exponentialParticipationRemainder W x) / A ^ k
  rw [sphericalPowerMoment_of_normalize hW k x hA, exponentialPowerLinearFluctuation_apply hW p x i]
  change Real.sqrt W * (B / A ^ k - F) =
    (Real.sqrt W * (B - F - (k : ℝ) * F * (A - 1)) -
      F * powerNormalizationRemainder k A * (Real.sqrt W * (A - 1) ^ 2)) / A ^ k
  have hD : A ^ k ≠ 0 := pow_ne_zero _ hA.ne'
  apply (eq_div_iff hD).2
  have hR := powerNormalizationRemainder_identity k A
  calc
    _ = Real.sqrt W * (B - F * A ^ k) := by
      rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hD]
    _ = _ := by linear_combination -Real.sqrt W * F * hR

set_option maxHeartbeats 1500000 in
theorem tendsto_sphericalPowerMomentFluctuationLaw [DecidableEq I] (p : I → ℕ) :
    Tendsto (sphericalPowerMomentFluctuationLaw p) atTop (𝓝 (sphericalPowerGaussianLaw p)) := by
  let F := exponentialPowerLinearFluctuation p
  let R (W : ℕ) (x : Fin W → ℝ) := (powerAverage 1 x, exponentialParticipationRemainder W x)
  have hF W : Measurable (F W) := (continuous_exponentialPowerLinearFluctuation p W).measurable
  have hR W : Measurable (R W) := (measurable_powerAverage W 1).prodMk (measurable_exponentialParticipationRemainder W)
  let c : ℝ × ℝ := (1, 0)
  let J (y : EuclideanSpace ℝ I) := (y, c)
  have hJ : Continuous J := continuous_id.prodMk continuous_const
  have hPair : Tendsto (fun W ↦ observationLaw (unitExpSample W) ((hF W).prodMk (hR W))) atTop
      (𝓝 ((sphericalPowerGaussianLaw p).map J)) :=
    tendsto_pairObservationLaw_of_constant_second unitExpSample hF hR (sphericalPowerGaussianLaw p) c
      (tendsto_exponentialPowerLinearFluctuationLaw p) tendsto_real_participationRemainderVector_far
  let T (q : EuclideanSpace ℝ I × (ℝ × ℝ)) : EuclideanSpace ℝ I :=
    WithLp.toLp 2 (fun i ↦ (q.1 i - ((p i).factorial : ℝ) *
      powerNormalizationRemainder (p i) q.2.1 * q.2.2) / (max q.2.1 (1 / 2 : ℝ)) ^ p i)
  have hT : Continuous T := by
    apply (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).comp
    apply continuous_pi
    intro i
    have hA : Continuous (fun q : EuclideanSpace ℝ I × (ℝ × ℝ) ↦ max q.2.1 (1 / 2 : ℝ)) :=
      (continuous_fst.comp continuous_snd).max continuous_const
    have hi : Continuous (fun q : EuclideanSpace ℝ I × (ℝ × ℝ) ↦ q.1 i) :=
      (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).comp continuous_fst
    exact (hi.sub (((continuous_powerNormalizationRemainder (p i)).comp
      (continuous_fst.comp continuous_snd)).const_mul _ |>.mul (continuous_snd.comp continuous_snd))).div
      (hA.pow _) (fun q ↦ pow_ne_zero _ ((by
        exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)) : 0 < max q.2.1 (1 / 2 : ℝ)).ne')
  let A (W : ℕ) (x : Fin W → ℝ) := T (F W x, R W x)
  have hA W : Measurable (A W) := hT.measurable.comp ((hF W).prodMk (hR W))
  have hALaw W : (observationLaw (unitExpSample W) ((hF W).prodMk (hR W))).map T =
      observationLaw (unitExpSample W) (hA W) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map hT.measurable ((hF W).prodMk (hR W))
  have hTar : ((sphericalPowerGaussianLaw p).map J).map T = sphericalPowerGaussianLaw p := by
    apply ProbabilityMeasure.toMeasure_injective
    change (((sphericalPowerGaussianLaw p : Measure (EuclideanSpace ℝ I)).map J).map T) = _
    rw [Measure.map_map hT.measurable hJ.measurable, show T ∘ J = id by
      funext x
      apply (WithLp.ext_iff 2).mpr
      funext i
      simp only [T, J, c, Function.comp_apply, id_eq, WithLp.ofLp_toLp,
        max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1), one_pow, mul_zero, sub_zero, div_one],
      Measure.map_id]
  have hAWeak : Tendsto (fun W ↦ observationLaw (unitExpSample W) (hA W)) atTop (𝓝 (sphericalPowerGaussianLaw p)) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hPair hT
    simpa only [hALaw, hTar] using h
  let G (W : ℕ) := sphericalPowerMomentFluctuation p W ∘ normalizeCoordinateWeights
  have hG W : Measurable (G W) :=
    (continuous_sphericalPowerMomentFluctuation p W).measurable.comp (measurable_normalizeCoordinateWeights W)
  have hFar (ε : ℝ) (hε : 0 < ε) : Tendsto (fun W ↦ (unitExpSample W).real
      {x | ε < dist (A W x) (G W x)}) atTop (𝓝 0) := by
    have hRemainder := tendsto_real_participationRemainderVector_far (1 / 4) (by norm_num)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRemainder
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    filter_upwards [eventually_ge_atTop 1] with W hW
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    have hAvg : powerAverage 1 x < 1 / 2 := by
      by_contra hn
      have hh : 1 / 2 ≤ powerAverage 1 x := le_of_not_gt hn
      have hEq : A W x = G W x := by
        apply (WithLp.ext_iff 2).mpr
        funext i
        change (F W x i - ((p i).factorial : ℝ) * powerNormalizationRemainder (p i) (powerAverage 1 x) *
          exponentialParticipationRemainder W x) / (max (powerAverage 1 x) (1 / 2 : ℝ)) ^ p i =
          sphericalPowerMomentFluctuation p W (normalizeCoordinateWeights x) i
        rw [max_eq_left hh]
        exact (sphericalPowerMomentFluctuation_of_exponential hW p x
          ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hh) i).symm
      exact (not_lt_of_ge hε.le) (by simpa [hEq] using hx)
    change (1 / 4 : ℝ) < dist (powerAverage 1 x, exponentialParticipationRemainder W x) ((1, 0) : ℝ × ℝ)
    rw [Prod.dist_eq, lt_max_iff, Real.dist_eq]
    exact Or.inl (by
      rw [abs_of_nonpos (by linarith : powerAverage 1 x - 1 ≤ 0)]
      linarith)
  have hWeak := tendsto_observationLaw_of_dist_tendsto_zero unitExpSample hA hG hAWeak hFar
  have hMap W : observationLaw (unitExpSample W) (hG W) = sphericalPowerMomentFluctuationLaw p W := by
    apply ProbabilityMeasure.toMeasure_injective
    change (unitExpSample W).map (sphericalPowerMomentFluctuation p W ∘ normalizeCoordinateWeights) =
      (sphericalCoordinateShareLaw W).map (sphericalPowerMomentFluctuation p W)
    rw [← Measure.map_map (continuous_sphericalPowerMomentFluctuation p W).measurable
      (measurable_normalizeCoordinateWeights W), sphericalCoordinateShareLaw_eq_map_unitExpSample]
  simpa only [hMap] using hWeak

end NHBandPoisson
