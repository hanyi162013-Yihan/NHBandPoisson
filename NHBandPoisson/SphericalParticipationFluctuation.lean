module

public import NHBandPoisson.ExponentialParticipationCLT
public import NHBandPoisson.SphericalMaximumGumbel

/-! The width-scaled spherical participation ratio has Gaussian
fluctuations of variance four around its limiting value two. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

def sphericalParticipationFluctuation (W : ℕ) (u : Fin W → ℝ) : ℝ :=
  Real.sqrt W * ((W : ℝ) * ∑ j, (u j) ^ 2 - 2)

theorem continuous_sphericalParticipationFluctuation (W : ℕ) :
    Continuous (sphericalParticipationFluctuation W) := by
  unfold sphericalParticipationFluctuation
  fun_prop

def sphericalParticipationFluctuationLaw (W : ℕ) : ProbabilityMeasure ℝ :=
  observationLaw (sphericalCoordinateShareLaw W) (continuous_sphericalParticipationFluctuation W).measurable

def exponentialParticipationRemainder (W : ℕ) (x : Fin W → ℝ) : ℝ :=
  Real.sqrt W * (powerAverage 1 x - 1) ^ 2

theorem measurable_exponentialParticipationRemainder (W : ℕ) :
    Measurable (exponentialParticipationRemainder W) :=
  (((measurable_powerAverage W 1).sub_const 1).pow_const 2).const_mul _

theorem exponentialParticipationLinearFluctuation_eq {W : ℕ} (hW : 0 < W) (x : Fin W → ℝ) :
    exponentialParticipationLinearFluctuation W x =
      Real.sqrt W * (powerAverage 2 x - 4 * powerAverage 1 x + 2) := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hSqrt : Real.sqrt (W : ℝ) ≠ 0 := (Real.sqrt_pos.2 hW').ne'
  have hScale : (Real.sqrt (W : ℝ))⁻¹ = Real.sqrt W / (W : ℝ) := by
    apply (eq_div_iff hW'.ne').mpr
    calc
      _ = (Real.sqrt (W : ℝ))⁻¹ * (Real.sqrt (W : ℝ)) ^ 2 :=
        congrArg ((Real.sqrt (W : ℝ))⁻¹ * ·) (Real.sq_sqrt hW'.le).symm
      _ = _ := by field_simp
  unfold exponentialParticipationLinearFluctuation powerAverage exponentialParticipationScore
  simp only [pow_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hScale]
  field_simp

theorem normalizedSphericalParticipation_eq {W : ℕ} (hW : 0 < W) (x : Fin W → ℝ)
    (hAvg : 0 < powerAverage 1 x) :
    (W : ℝ) * ∑ j, (normalizeCoordinateWeights x j) ^ 2 =
      powerAverage 2 x / (powerAverage 1 x) ^ 2 := by
  let s := ∑ j : Fin W, x j
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hA : powerAverage 1 x = s / W := by simp [powerAverage, s]
  have hs : 0 < s := (div_pos_iff_of_pos_right hW').mp (hA ▸ hAvg)
  change (W : ℝ) * ∑ j : Fin W, (x j / s) ^ 2 = _
  rw [hA]
  unfold powerAverage
  simp only [div_pow, ← Finset.sum_div]
  field_simp

theorem sphericalParticipationFluctuation_of_exp {W : ℕ} (hW : 0 < W) (x : Fin W → ℝ)
    (hAvg : 0 < powerAverage 1 x) :
    sphericalParticipationFluctuation W (normalizeCoordinateWeights x) =
      (exponentialParticipationLinearFluctuation W x - 2 * exponentialParticipationRemainder W x) /
        (powerAverage 1 x) ^ 2 := by
  unfold sphericalParticipationFluctuation exponentialParticipationRemainder
  rw [normalizedSphericalParticipation_eq hW x hAvg, exponentialParticipationLinearFluctuation_eq hW x]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem tendsto_real_participationRemainderVector_far (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun W : ℕ ↦ (unitExpSample W).real {x |
      ε < dist (powerAverage 1 x, exponentialParticipationRemainder W x) ((1, 0) : ℝ × ℝ)})
      atTop (𝓝 0) := by
  let d (W : ℕ) := (W : ℝ) ^ (-(1 / 3 : ℝ))
  have hD : Tendsto d atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hR : Tendsto (fun W : ℕ ↦ (W : ℝ) ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop
  have hBound : ∀ᶠ W in atTop, (unitExpSample W).real {x |
      ε < dist (powerAverage 1 x, exponentialParticipationRemainder W x) ((1, 0) : ℝ × ℝ)} ≤ d W := by
    filter_upwards [eventually_ge_atTop 1, hD.eventually (gt_mem_nhds hε), hR.eventually (gt_mem_nhds hε)]
      with W hW hSmall hSmall'
    have hW' : (0 : ℝ) < W := by exact_mod_cast (show 0 < W from hW)
    have hd : 0 < d W := Real.rpow_pos_of_pos hW' _
    have hPow : d W ^ 2 = (W : ℝ) ^ (-(2 / 3 : ℝ)) := by
      unfold d
      rw [← Real.rpow_mul_natCast hW'.le]
      norm_num
    have hExp : Real.sqrt W * d W ^ 2 = (W : ℝ) ^ (-(1 / 6 : ℝ)) := by
      rw [hPow, Real.sqrt_eq_rpow, ← Real.rpow_add hW']
      norm_num
    have hCheb : (unitExpSample W).real {x | d W ≤ |powerAverage 1 x - 1|} ≤ d W := by
      refine (measureReal_unitExpSample_averageDeviation_le hW hd).trans_eq ?_
      have hInv : (W : ℝ)⁻¹ = (W : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg hW'.le, Real.rpow_one]
      rw [hPow, hInv, ← Real.rpow_sub hW']
      unfold d
      norm_num
    apply (measureReal_mono (s₂ := {x : Fin W → ℝ | d W ≤ |powerAverage 1 x - 1|}) ?_).trans hCheb
    intro x hx
    by_contra hn
    have hA : |powerAverage 1 x - 1| ≤ d W := le_of_lt (not_le.mp hn)
    have hRem : exponentialParticipationRemainder W x ≤ Real.sqrt W * d W ^ 2 := by
      unfold exponentialParticipationRemainder
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      rw [← sq_abs (powerAverage 1 x - 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hA 2
    have hRem₀ : 0 ≤ exponentialParticipationRemainder W x := by unfold exponentialParticipationRemainder; positivity
    change ε < dist (powerAverage 1 x, exponentialParticipationRemainder W x) ((1, 0) : ℝ × ℝ) at hx
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hRem₀, lt_max_iff] at hx
    exact hx.elim (fun h ↦ (hA.trans_lt hSmall).not_gt h) (fun h ↦
      ((hRem.trans_eq hExp).trans_lt hSmall').not_gt h)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hBound


set_option maxHeartbeats 1250000 in
theorem tendsto_linearAndSphericalParticipationFluctuationLaw :
    Tendsto (fun W ↦ observationLaw (unitExpSample W)
      ((continuous_exponentialParticipationLinearFluctuation W).measurable.prodMk
        ((continuous_sphericalParticipationFluctuation W).measurable.comp
          (measurable_normalizeCoordinateWeights W)))) atTop
      (𝓝 (participationGaussianLaw.map (fun x ↦ (x, x)))) := by
  let F := exponentialParticipationLinearFluctuation
  let R (W : ℕ) (x : Fin W → ℝ) := (powerAverage 1 x, exponentialParticipationRemainder W x)
  have hF W : Measurable (F W) := (continuous_exponentialParticipationLinearFluctuation W).measurable
  have hR W : Measurable (R W) := (measurable_powerAverage W 1).prodMk (measurable_exponentialParticipationRemainder W)
  let c : ℝ × ℝ := (1, 0)
  let J (x : ℝ) : ℝ × (ℝ × ℝ) := (x, c)
  have hJ : Continuous J := continuous_id.prodMk continuous_const
  have hPair : Tendsto (fun W ↦ observationLaw (unitExpSample W) ((hF W).prodMk (hR W))) atTop
      (𝓝 (participationGaussianLaw.map J)) :=
    tendsto_pairObservationLaw_of_constant_second unitExpSample hF hR participationGaussianLaw c
      tendsto_exponentialParticipationLinearFluctuationLaw tendsto_real_participationRemainderVector_far
  let T (p : ℝ × (ℝ × ℝ)) := (p.1 - 2 * p.2.2) / (max p.2.1 (1 / 2 : ℝ)) ^ 2
  have hT : Continuous T := by
    have hA : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ max p.2.1 (1 / 2 : ℝ)) :=
      (continuous_fst.comp continuous_snd).max continuous_const
    exact (continuous_fst.sub ((continuous_snd.comp continuous_snd).const_mul 2)).div
      (hA.pow 2) (fun p ↦ pow_ne_zero 2 ((by
        exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)) : 0 < max p.2.1 (1 / 2 : ℝ)).ne')
  let B (p : ℝ × (ℝ × ℝ)) := (p.1, T p)
  have hB : Continuous B := continuous_fst.prodMk hT
  let A (W : ℕ) (x : Fin W → ℝ) := B (F W x, R W x)
  have hA W : Measurable (A W) := hB.measurable.comp ((hF W).prodMk (hR W))
  have hALaw W : (observationLaw (unitExpSample W) ((hF W).prodMk (hR W))).map B =
      observationLaw (unitExpSample W) (hA W) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map hB.measurable ((hF W).prodMk (hR W))
  let diagonal (x : ℝ) := (x, x)
  have hTar : (participationGaussianLaw.map J).map B = participationGaussianLaw.map diagonal := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((participationGaussianLaw : Measure ℝ).map J).map B = _
    rw [Measure.map_map hB.measurable hJ.measurable, show B ∘ J = diagonal by
      funext x
      norm_num [B, T, J, c, diagonal]]
    rfl
  have hAWeak : Tendsto (fun W ↦ observationLaw (unitExpSample W) (hA W)) atTop
      (𝓝 (participationGaussianLaw.map diagonal)) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hPair hB
    simpa only [hALaw, hTar] using h
  let G (W : ℕ) (x : Fin W → ℝ) := (F W x,
    sphericalParticipationFluctuation W (normalizeCoordinateWeights x))
  have hG W : Measurable (G W) := (hF W).prodMk
    ((continuous_sphericalParticipationFluctuation W).measurable.comp (measurable_normalizeCoordinateWeights W))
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
        refine Prod.ext ?_ ?_
        · rfl
        rw [show (A W x).2 = (F W x - 2 * exponentialParticipationRemainder W x) /
            (max (powerAverage 1 x) (1 / 2 : ℝ)) ^ 2 by rfl, max_eq_left hh]
        exact (sphericalParticipationFluctuation_of_exp hW x ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hh)).symm
      exact (not_lt_of_ge hε.le) (by simpa [hEq] using hx)
    change (1 / 4 : ℝ) < dist (powerAverage 1 x, exponentialParticipationRemainder W x) ((1, 0) : ℝ × ℝ)
    rw [Prod.dist_eq, lt_max_iff, Real.dist_eq]
    exact Or.inl (by
      rw [abs_of_nonpos (by linarith : powerAverage 1 x - 1 ≤ 0)]
      linarith)
  exact tendsto_observationLaw_of_dist_tendsto_zero unitExpSample hA hG hAWeak hFar

theorem tendsto_sphericalParticipationFluctuationLaw :
    Tendsto sphericalParticipationFluctuationLaw atTop (𝓝 participationGaussianLaw) := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    tendsto_linearAndSphericalParticipationFluctuationLaw continuous_snd
  have hMap W : (observationLaw (unitExpSample W)
      ((continuous_exponentialParticipationLinearFluctuation W).measurable.prodMk
        ((continuous_sphericalParticipationFluctuation W).measurable.comp
          (measurable_normalizeCoordinateWeights W)))).map Prod.snd = sphericalParticipationFluctuationLaw W := by
    apply ProbabilityMeasure.toMeasure_injective
    let G := sphericalParticipationFluctuation W
    let norm := normalizeCoordinateWeights (W := W)
    have hG := (continuous_sphericalParticipationFluctuation W).measurable
    have hNorm := measurable_normalizeCoordinateWeights W
    have hBoth : Measurable (fun x ↦ (exponentialParticipationLinearFluctuation W x, G (norm x))) :=
      (continuous_exponentialParticipationLinearFluctuation W).measurable.prodMk (hG.comp hNorm)
    change ((unitExpSample W).map (fun x ↦ (exponentialParticipationLinearFluctuation W x, G (norm x)))).map
      Prod.snd = (sphericalCoordinateShareLaw W).map G
    rw [Measure.map_map measurable_snd hBoth,
      show Prod.snd ∘ (fun x ↦ (exponentialParticipationLinearFluctuation W x, G (norm x))) = G ∘ norm from rfl,
      ← Measure.map_map hG hNorm, sphericalCoordinateShareLaw_eq_map_unitExpSample]
  have hLim : (participationGaussianLaw.map (fun x ↦ (x, x))).map Prod.snd = participationGaussianLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((participationGaussianLaw : Measure ℝ).map (fun x ↦ (x, x))).map Prod.snd = _
    have hD : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
    rw [Measure.map_map measurable_snd hD,
      show Prod.snd ∘ (fun x : ℝ ↦ (x, x)) = id from rfl, Measure.map_id]
  simpa only [hMap, hLim] using h

end NHBandPoisson
