module

public import NHBandPoisson.DelocalizedAsymptoticCenteredSiteEntropyLimit
public import NHBandPoisson.DelocalizedConditionedMassRange
public import NHBandPoisson.FlatProfilePowerBias

/-! At the stronger delocalization scale the block-profile entropy
deficit vanishes even after multiplying by the square root of dimension. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

def dimensionScaledRawSiteEntropy {L : ℕ} (n : ℕ) (P : BandMatrix (n + 1) L) : ℝ :=
  dimensionScaledAsymptoticCenteredSiteEntropy n P +
    Real.sqrt ((((n + 1) * L : ℕ) : ℝ)) * sphericalEntropyDeficit (markedBlockMass P)

theorem measurable_dimensionScaledRawSiteEntropy {L : ℕ} (n : ℕ) :
    Measurable (dimensionScaledRawSiteEntropy (L := L) n) := by
  have hM : Measurable (markedBlockMass (W := n + 1) (ℓ := L)) :=
    Measurable.of_eval fun b ↦ (continuous_markedBlockMass b).measurable
  exact (measurable_dimensionScaledAsymptoticCenteredSiteEntropy n).add
    (((continuous_sphericalEntropyDeficit L).measurable.comp hM).const_mul _)

theorem dimensionScaledRawSiteEntropy_eq {L : ℕ} (n : ℕ) (P : BandMatrix (n + 1) L) :
    dimensionScaledRawSiteEntropy n P = Real.sqrt ((((n + 1) * L : ℕ) : ℝ)) *
      (markedSiteEntropyDeficit P - sphericalEntropyDeficitLimit) := by
  rw [dimensionScaledRawSiteEntropy, dimensionScaledAsymptoticCenteredSiteEntropy_eq]
  ring

theorem exists_blockMassEntropyDeficit_quadratic_bound :
    ∃ C > 0, ∀ {W L : ℕ}, 0 < L → ∀ {v : BandVector W L}, totalMass v = 1 →
      ∀ {η : ℝ}, 0 ≤ η → η ≤ 1 → (∀ b, |(L : ℝ) * blockMass v b - 1| ≤ η) →
        |blockMassEntropyDeficit v| ≤ C * η ^ 2 := by
  obtain ⟨C, hC, hBound⟩ := exists_relativeBlockPowerAverage_quadratic_bound 2
  refine ⟨C, hC, ?_⟩
  intro W L hL v hv η hη hη₁ hFlat
  obtain ⟨hNonneg, hD⟩ := blockMassEntropyDeficit_bounds hL hv
  rw [abs_of_nonneg hNonneg]
  have hRel : normalizedBlockIPR v = relativeBlockPowerAverage 2 (blockMass v) := by
    have h : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    rw [relativeBlockPowerAverage_eq_sum, pow_two, mul_div_cancel_right₀ _ h]
    rfl
  rw [hRel] at hD
  exact hD.trans ((le_abs_self _).trans (hBound hL hv hη hη₁ hFlat))

set_option maxHeartbeats 2000000 in
theorem theorem1_1_conditionedRawSiteEntropyLimit
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (W L : ℕ → ℕ) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (hFast : Tendsto (fun n ↦ Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ)) *
        delocalizationMassAmplitude (W n + 1) (L n) ^ 2) atTop (𝓝 0))
    (E : ∀ n, Set (ℂ × (Fin (L n) → ℝ))) (hE : ∀ n, MeasurableSet (E n))
    (hBulk : ∀ n, E n ⊆ Prod.fst ⁻¹' bulk δ)
    (hPos : ∀ n, rightEigenpairIntensity (W n + 1) (L n) (spectralAndBlockMasses ⁻¹' E n) ≠ 0)
    {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (hFloor : ∀ᶠ n in atTop, c * (((((W n + 1) * L n) : ℕ) : ℝ)) ^ (-A) ≤
      (rightEigenpairIntensity (W n + 1) (L n)).real (spectralAndBlockMasses ⁻¹' E n)) :
    let : ∀ n, IsProbabilityMeasure (rightEigenpairIntensity (W n + 1) (L n)) :=
      fun n ↦ isProbabilityMeasure_rightEigenpairIntensity (Nat.succ_pos _) (by have := hL n; omega)
    let M n := conditionedEigenpairGeometryLaw (rightEigenpairIntensity (W n + 1) (L n)) (E n) (hPos n)
    ∀ {R : ∀ n, (ℂ × (Fin (L n) → ℝ)) → X} (hR : ∀ n, Measurable (R n)) {H : ProbabilityMeasure X},
      Tendsto (fun n ↦ (M n).map (R n ∘ spectralAndBlockMasses)) atTop (𝓝 H) →
      Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (W n + 1) (L n)))
        (((hR n).comp measurable_spectralAndBlockMasses).prodMk
          ((measurable_dimensionScaledRawSiteEntropy (W n)).comp measurable_snd)))
        atTop (𝓝 (H.prod sphericalEntropyGaussianLaw)) := by
  intro _ M R hR H hWeak
  have hL₀ n : 0 < L n := by have := hL n; omega
  have hScale := tendsto_delocalizedBlockScale_of_quadraticBiasScale W L hL₀ hN hFast
  obtain ⟨C, hC, hFlat⟩ := exists_delocalizedBlockMassTolerance_for_conditionedRingEigenline W L hL hN
    hδ hδ' hScale hE hBulk hA hc hFloor
  let η n := delocalizedBlockMassTolerance C (W n + 1) (L n)
  have hη n : 0 ≤ η n := delocalizedBlockMassTolerance_nonneg C hC.le _ _
  obtain ⟨hηZero, hηRate⟩ := tendsto_delocalizedBlockMassTolerance_and_scaled_square
    (fun n ↦ W n + 1) L (fun n ↦ Nat.succ_pos _) hL₀ hFast hC.le
  have hBlock := theorem1_1_conditionedAsymptoticCenteredSiteEntropyLimit W L hL hN hδ hδ'
    hScale E hE hBulk hPos hA hc hFloor hR hWeak
  let μ n := (M n : Measure (EigenpairMark (W n + 1) (L n)))
  let J n (e : EigenpairMark (W n + 1) (L n)) := R n (spectralAndBlockMasses e)
  let F n (e : EigenpairMark (W n + 1) (L n)) := (J n e, dimensionScaledAsymptoticCenteredSiteEntropy (W n) e.2)
  let G n (e : EigenpairMark (W n + 1) (L n)) := (J n e, dimensionScaledRawSiteEntropy (W n) e.2)
  let d n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ))
  have hJ n : Measurable (J n) := (hR n).comp measurable_spectralAndBlockMasses
  have hF n : Measurable (F n) := (hJ n).prodMk
    ((measurable_dimensionScaledAsymptoticCenteredSiteEntropy (W n)).comp measurable_snd)
  have hG n : Measurable (G n) := (hJ n).prodMk ((measurable_dimensionScaledRawSiteEntropy (W n)).comp measurable_snd)
  apply tendsto_observationLaw_of_dist_tendsto_zero μ hF hG hBlock
  intro ε hε
  obtain ⟨A₀, hA₀, hBound⟩ := exists_blockMassEntropyDeficit_quadratic_bound
  have hRate : Tendsto (fun n ↦ A₀ * (d n * η n ^ 2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hηRate.const_mul A₀
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hFlat
  filter_upwards [hηZero.eventually_le_const zero_lt_one, hRate.eventually (gt_mem_nhds hε)] with n hη₁ hSmall
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  have hActual : ∀ᵐ e ∂μ n, e.2 ∈ lineProjector '' {v | totalMass v = 1} :=
    cond_absolutelyContinuous.ae_le ((ae_rightEigenpairIntensity_positiveBlockProjector
      (Nat.succ_pos _) (hL n)).mono fun _ h ↦ h.1)
  filter_upwards [hActual] with e he hFar
  by_contra hBad
  obtain ⟨v, hv, hP⟩ := he
  have hM : markedBlockMass e.2 = blockMass v := by rw [← hP]; exact funext (markedBlockMass_lineProjector v)
  have hFlatV : ∀ b, |(L n : ℝ) * blockMass v b - 1| ≤ η n := by
    intro b
    rw [← hM]
    exact le_of_not_gt (fun h ↦ hBad ⟨b, h⟩)
  have hDist : dist (F n e) (G n e) = d n * |blockMassEntropyDeficit v| := by
    rw [Prod.dist_eq, Real.dist_eq]
    change max (dist (J n e) (J n e)) |(F n e).2 - (G n e).2| = _
    rw [dist_self, max_eq_right (abs_nonneg _), abs_sub_comm]
    change |(F n e).2 + d n * sphericalEntropyDeficit (markedBlockMass e.2) - (F n e).2| = _
    rw [add_sub_cancel_left, hM, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rfl
  have hNear : dist (F n e) (G n e) ≤ A₀ * (d n * η n ^ 2) := by
    rw [hDist]
    calc
      _ ≤ d n * (A₀ * η n ^ 2) := mul_le_mul_of_nonneg_left
        (hBound (hL₀ n) hv (hη n) hη₁ hFlatV) (Real.sqrt_nonneg _)
      _ = _ := by ring
  exact (not_lt_of_ge (hNear.trans hSmall.le)) hFar

end NHBandPoisson
