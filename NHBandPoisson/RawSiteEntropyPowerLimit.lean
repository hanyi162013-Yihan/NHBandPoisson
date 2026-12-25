module

public import NHBandPoisson.AsymptoticCenteredSiteEntropyPowerLimit
public import NHBandPoisson.DelocalizedRawSiteEntropyLimit
public import NHBandPoisson.RawFactorialCenteredSitePowerMoments

/-! At the stronger bandwidth scale, the entropy and power block
profile biases vanish together at square-root dimension scale. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

variable {I : Type*}

def dimensionScaledRawSiteEntropyPower {L : ℕ} (p : I → ℕ) (n : ℕ)
    (P : BandMatrix (n + 1) L) : EuclideanSpace ℝ (Option I) :=
  WithLp.toLp 2 (fun
    | none => dimensionScaledRawSiteEntropy n P
    | some i => dimensionScaledRawFactorialCenteredSitePowerMoment p n P i)

variable [Fintype I]

theorem measurable_dimensionScaledRawSiteEntropyPower {L : ℕ} (p : I → ℕ) (n : ℕ) :
    Measurable (dimensionScaledRawSiteEntropyPower (L := L) p n) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Option I ↦ ℝ)).measurable.comp
  apply Measurable.of_eval
  intro i
  cases i with
  | none => exact measurable_dimensionScaledRawSiteEntropy n
  | some i =>
    exact (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable.comp
      (measurable_dimensionScaledRawFactorialCenteredSitePowerMoment p n)

set_option maxHeartbeats 1500000 in
theorem tendsto_rawSiteEntropyPowerJointLaw_of_profileBias
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (p : I → ℕ) (W L : ℕ → ℕ) (hL : ∀ n, 0 < L n)
    (M : ∀ n, ProbabilityMeasure (EigenpairMark (W n + 1) (L n)))
    {R : ∀ n, (ℂ × (Fin (L n) → ℝ)) → X} (hR : ∀ n, Measurable (R n))
    (hMass : ∀ n, ∀ᵐ e ∂(M n : Measure (EigenpairMark (W n + 1) (L n))),
      e.2 ∈ lineProjector '' {v | totalMass v = 1})
    (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n) (hSmall : ∀ᶠ n in atTop, η n ≤ 1)
    (hRate : Tendsto (fun n ↦ Real.sqrt ((((W n + 1) * L n : ℕ) : ℝ)) * η n ^ 2) atTop (𝓝 0))
    (hFlat : Tendsto (fun n ↦ (M n : Measure (EigenpairMark (W n + 1) (L n))).real
      {e | ∃ b, η n < |(L n : ℝ) * markedBlockMass e.2 b - 1|}) atTop (𝓝 0))
    {Q : ProbabilityMeasure (X × EuclideanSpace ℝ (Option I))}
    (hWeak : Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (W n + 1) (L n)))
      (((hR n).comp measurable_spectralAndBlockMasses).prodMk
        ((measurable_dimensionScaledAsymptoticCenteredSiteEntropyPower p (W n)).comp measurable_snd)))
      atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (W n + 1) (L n)))
      (((hR n).comp measurable_spectralAndBlockMasses).prodMk
        ((measurable_dimensionScaledRawSiteEntropyPower p (W n)).comp measurable_snd))) atTop (𝓝 Q) := by
  obtain ⟨C₀, hC₀, hEntropy⟩ := exists_blockMassEntropyDeficit_quadratic_bound
  choose C hC hPower using fun i : I ↦ exists_relativeBlockPowerAverage_quadratic_bound (p i)
  let d n := Real.sqrt ((((W n + 1) * L n : ℕ) : ℝ))
  let c : Option I → ℝ := fun
    | none => C₀
    | some i => ((p i).factorial : ℝ) * C i
  let a n i := c i * (d n * η n ^ 2)
  have ha (i : Option I) : Tendsto (fun n ↦ a n i) atTop (𝓝 0) := by
    simpa only [mul_zero] using hRate.const_mul (c i)
  apply tendsto_jointObservation_of_coordinateErrorEnvelope (fun n ↦ (M n : Measure _))
    (fun n ↦ (hR n).comp measurable_spectralAndBlockMasses)
    (fun n ↦ (measurable_dimensionScaledAsymptoticCenteredSiteEntropyPower p (W n)).comp measurable_snd)
    (fun n ↦ (measurable_dimensionScaledRawSiteEntropyPower p (W n)).comp measurable_snd)
      hWeak _ hFlat a ha
  filter_upwards [hSmall] with n hSmallₙ
  filter_upwards [hMass n] with e he hOut i
  obtain ⟨v, hv, hP⟩ := he
  have hM : markedBlockMass e.2 = blockMass v := hP ▸ funext (markedBlockMass_lineProjector v)
  have hFlat' b : |(L n : ℝ) * markedBlockMass e.2 b - 1| ≤ η n :=
    le_of_not_gt fun h ↦ hOut ⟨b, h⟩
  have hd : 0 ≤ d n := Real.sqrt_nonneg _
  cases i with
  | none =>
    let F := dimensionScaledAsymptoticCenteredSiteEntropy (W n) e.2
    let B := sphericalEntropyDeficit (markedBlockMass e.2)
    change |F - (F + d n * B)| ≤ C₀ * (d n * η n ^ 2)
    rw [show F - (F + d n * B) = -(d n * B) by ring, abs_neg, abs_mul, abs_of_nonneg hd]
    have hB : |B| ≤ C₀ * η n ^ 2 := by
      change |sphericalEntropyDeficit (markedBlockMass e.2)| ≤ _
      rw [hM]
      exact hEntropy (hL n) hv (hη n) hSmallₙ (hM ▸ hFlat')
    exact (mul_le_mul_of_nonneg_left hB hd).trans_eq (by ring)
  | some i =>
    let B := relativeBlockPowerAverage (p i) (markedBlockMass e.2)
    let T := dimensionNormalizedMarkedSitePowerMoment (p i) e.2
    let f := ((p i).factorial : ℝ)
    have hSum : (∑ b, markedBlockMass e.2 b) = 1 := by rw [hM]; exact hv
    have hB : |B - 1| ≤ C i * η n ^ 2 := hPower i (hL n) hSum (hη n) hSmallₙ hFlat'
    change |d n * (T - B * f) - d n * (T - f)| ≤ (f * C i) * (d n * η n ^ 2)
    rw [show d n * (T - B * f) - d n * (T - f) = -(d n * f * (B - 1)) by ring,
      abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hd (by dsimp [f]; positivity))]
    exact (mul_le_mul_of_nonneg_left hB (mul_nonneg hd (by dsimp [f]; positivity))).trans_eq (by ring)

set_option maxHeartbeats 2000000 in
theorem theorem1_1_conditionedRawSiteEntropyPowerLimit
    [DecidableEq I] (p : I → ℕ) {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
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
          ((measurable_dimensionScaledRawSiteEntropyPower p (W n)).comp measurable_snd)))
        atTop (𝓝 (H.prod (sphericalEntropyPowerGaussianLaw p))) := by
  intro _ M R hR H hWeak
  have hL₀ n : 0 < L n := by have := hL n; omega
  have hScale := tendsto_delocalizedBlockScale_of_quadraticBiasScale W L hL₀ hN hFast
  obtain ⟨C, hC, hFlat⟩ := exists_delocalizedBlockMassTolerance_for_conditionedRingEigenline W L hL hN
    hδ hδ' hScale hE hBulk hA hc hFloor
  let η n := delocalizedBlockMassTolerance C (W n + 1) (L n)
  have hη n : 0 ≤ η n := delocalizedBlockMassTolerance_nonneg C hC.le _ _
  obtain ⟨hηZero, hηRate⟩ := tendsto_delocalizedBlockMassTolerance_and_scaled_square
    (fun n ↦ W n + 1) L (fun n ↦ Nat.succ_pos _) hL₀ hFast hC.le
  have hActual n : ∀ᵐ e ∂(M n : Measure (EigenpairMark (W n + 1) (L n))),
      e.2 ∈ lineProjector '' {v | totalMass v = 1} :=
    cond_absolutelyContinuous.ae_le ((ae_rightEigenpairIntensity_positiveBlockProjector
      (Nat.succ_pos _) (hL n)).mono fun _ h ↦ h.1)
  exact tendsto_rawSiteEntropyPowerJointLaw_of_profileBias p W L hL₀ M hR hActual
    η hη (hηZero.eventually_le_const zero_lt_one) hηRate hFlat
    (theorem1_1_conditionedAsymptoticCenteredSiteEntropyPowerLimit p W L hL hN hδ hδ'
      hScale E hE hBulk hPos hA hc hFloor hR hWeak)

end NHBandPoisson
