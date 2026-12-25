module

public import NHBandPoisson.RingCriticalQuadraticVariation
public import NHBandPoisson.RingIncrementPathCell
public import NHBandPoisson.WeakLimitShrinkingBall

/-! A positive critical length-to-width ratio rules out simultaneous
equidistribution of all block masses to a vanishing relative tolerance. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem measure_singleton_one_eq_zero_of_absolutelyContinuous_normalizedBridge
    {ratio : ℝ} (hRatio : 0 < ratio) {R : Measure C(unitInterval, ℝ)}
    (hR : R ≪ ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
      (unitIntervalNormalizedExponentialPath (Real.sqrt ratio)) : Measure C(unitInterval, ℝ))) :
    R {1} = 0 := by
  have hQ := ae_tendsto_logQuadraticVariation_of_absolutelyContinuous_normalizedBridge
    le_rfl zero_lt_one (Real.sqrt ratio) hR
  have hPos : 0 < Real.sqrt ratio ^ 2 * (1 / (2 * (1 - 0) / 3)) := by
    rw [Real.sq_sqrt hRatio.le]
    positivity
  have hOne (m : ℕ) : unitDyadicLogQuadraticVariation m (1 : C(unitInterval, ℝ)) = 0 := by
    simp [unitDyadicLogQuadraticVariation]
  have hAvoid : ∀ᵐ f ∂R, f ∉ ({1} : Set C(unitInterval, ℝ)) := by
    filter_upwards [hQ] with f hf
    intro hm
    have he : f = 1 := mem_singleton_iff.mp hm
    subst f
    simp only [hOne] at hf
    exact hPos.ne' (tendsto_nhds_unique hf tendsto_const_nhds)
  simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hAvoid

theorem ringScaledBlockMassReadout_mem_closedBall_one_iff
    (k : ℕ) {W ε : ℝ} (hW : 0 < W) (hε : 0 ≤ ε) (y : RingIncrements (k + 1)) :
    ringScaledBlockMassReadout (k + 1) W y ∈ Metric.closedBall (1 : C(unitInterval, ℝ)) ε ↔
      ∀ j : Fin (k + 1), |((k + 1 : ℕ) : ℝ) *
        normalizedProfileBlockMass ((pinnedIncrementEquiv k).symm y) j - 1| ≤ ε := by
  let ℓ := k + 1
  let c := Real.sqrt (W / (ℓ : ℝ))
  let a := Real.sqrt ((ℓ : ℝ) / W)
  let X := ringIncrementPathReadout ℓ c y
  let M := ringPathSiteMean ℓ (exponentialPath a X)
  let g (s : ℝ) := M⁻¹ * Real.exp (a * s)
  let f := ringScaledBlockMassReadout ℓ W y
  have hg : Monotone g := fun _ _ h ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)))
      (inv_nonneg.mpr (ringPathSiteMean_exponentialPath_pos (Nat.succ_pos k) a X).le)
  have hf (t : unitInterval) : f t = g (X t) := rfl
  have hSite (j : Fin ℓ) := ringScaledBlockMassReadout_at_site k hW y j
  change f ∈ Metric.closedBall 1 ε ↔ _
  rw [Metric.mem_closedBall, dist_eq_norm, ContinuousMap.norm_le _ hε]
  simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, Real.norm_eq_abs]
  refine ⟨fun h j ↦ by rw [← hSite j]; exact h (quadraticRingSiteTime j), ?_⟩
  intro h t
  obtain ⟨j, l, θ, hθ, hθ', hCell⟩ :=
    exists_ringIncrementPathReadout_cell (Nat.succ_pos k) c y t
  change X t = (1 - θ) * X (quadraticRingSiteTime j) + θ * X (quadraticRingSiteTime l) at hCell
  let u := X (quadraticRingSiteTime j)
  let v := X (quadraticRingSiteTime l)
  have hθc := sub_nonneg.mpr hθ'
  have hlo : min u v ≤ X t := by
    rw [hCell]
    change min u v ≤ (1 - θ) * u + θ * v
    calc
      min u v = (1 - θ) * min u v + θ * min u v := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hθc)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hθ)
  have hhi : X t ≤ max u v := by
    rw [hCell]
    change (1 - θ) * u + θ * v ≤ max u v
    calc
      _ ≤ (1 - θ) * max u v + θ * max u v :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hθc)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ)
      _ = max u v := by ring
  have ha (i : Fin ℓ) : |g (X (quadraticRingSiteTime i)) - 1| ≤ ε := by
    rw [← hf, hSite]
    exact h i
  have hu : |g u - 1| ≤ ε := ha j
  have hv : |g v - 1| ≤ ε := ha l
  rw [hf, abs_le]
  constructor
  · have hMin : -ε ≤ g (min u v) - 1 := by
      rcases le_total u v with huv | hvu
      · rw [min_eq_left huv]; exact (abs_le.mp hu).1
      · rw [min_eq_right hvu]; exact (abs_le.mp hv).1
    exact hMin.trans (sub_le_sub_right (hg hlo) 1)
  · have hMax : g (max u v) - 1 ≤ ε := by
      rcases le_total u v with huv | hvu
      · rw [max_eq_right huv]; exact (abs_le.mp hv).2
      · rw [max_eq_left hvu]; exact (abs_le.mp hu).2
    exact (sub_le_sub_right (hg hhi) 1).trans hMax

theorem tendsto_rightEigenline_blockEquidistributionProbability_zero_of_positive_ratio
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    {ratio B : ℝ} (hRatioPos : 0 < ratio) (hB : 0 ≤ B)
    (hRatio : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 ratio))
    (hEnergy : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ B)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hSmall : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) :
      Measure (RingIncrements (k n + 1))).real
        {y | ∀ j, |((k n + 1 : ℕ) : ℝ) *
          normalizedProfileBlockMass ((pinnedIncrementEquiv (k n)).symm y) j - 1| ≤ ε n})
      atTop (𝓝 0) := by
  let W (n : ℕ) := ((m n + 2 : ℕ) : ℝ)
  let F (n : ℕ) := ringScaledBlockMassReadout (k n + 1) (W n)
  let μ (n : ℕ) := rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)
  let P (n : ℕ) := (μ n).map (F n)
  obtain ⟨_, _, hExtract⟩ := exists_comparison_rightEigenlineScaledBlockMassPath_subsequences
    m k z hk hK hz hWidth hRatioPos.le hB hRatio hEnergy
  have h := tendsto_measureReal_closedBall_of_subseq_weakLimits_singleton_eq_zero P 1 hSmall
    (fun ψ hψ ↦ by
      obtain ⟨φ, hφ, R, hR, hAC, _⟩ := hExtract ψ hψ
      exact ⟨φ, hφ, R, hR,
        measure_singleton_one_eq_zero_of_absolutelyContinuous_normalizedBridge hRatioPos hAC⟩)
  refine h.congr fun n ↦ ?_
  have hMeas : Measurable (F n) :=
    (continuous_ringScaledBlockMassReadout (Nat.succ_pos (k n)) (W n)).measurable
  have hW : 0 < W n := by dsimp [W]; positivity
  change ((μ n).map (F n) : Measure C(unitInterval, ℝ)).real (Metric.closedBall 1 (ε n)) = _
  rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply hMeas Metric.isClosed_closedBall.measurableSet]
  congr 1
  ext y
  exact ringScaledBlockMassReadout_mem_closedBall_one_iff (k n) hW (hε n) y

theorem tendsto_leftEigenline_blockEquidistributionProbability_zero_of_positive_ratio
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    {ratio B : ℝ} (hRatioPos : 0 < ratio) (hB : 0 ≤ B)
    (hRatio : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 ratio))
    (hEnergy : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ B)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hSmall : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ (leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n) :
      Measure (RingIncrements (k n + 1))).real
        {y | ∀ j, |((k n + 1 : ℕ) : ℝ) *
          normalizedProfileBlockMass ((pinnedIncrementEquiv (k n)).symm y) j - 1| ≤ ε n})
      atTop (𝓝 0) := by
  have hNorm (n : ℕ) : ‖Complex.conjCLE (z n)‖ = ‖z n‖ := Complex.norm_conj _
  simpa only [leftEigenlineIncrementLaw_eq_right_conj] using
    tendsto_rightEigenline_blockEquidistributionProbability_zero_of_positive_ratio
      m k (fun n ↦ Complex.conjCLE (z n)) hk hK (fun n ↦ by rw [hNorm]; exact hz n)
      hWidth hRatioPos hB hRatio (by simpa only [hNorm] using hEnergy) hε hSmall

end NHBandPoisson
