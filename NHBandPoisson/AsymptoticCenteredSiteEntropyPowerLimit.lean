module

public import NHBandPoisson.CoordinateErrorObservationLimit
public import NHBandPoisson.DelocalizedAsymptoticCenteredSiteEntropyLimit
public import NHBandPoisson.DelocalizedDimensionScaledSiteEntropyPowerLimit
public import NHBandPoisson.FactorialCenteredSitePowerMomentLimit

/-! Replacing the exact within-block means by their limits preserves
the joint dimension-scale law under the delocalization condition. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

variable {I : Type*}

def dimensionScaledAsymptoticCenteredSiteEntropyPower {L : ℕ} (p : I → ℕ) (n : ℕ)
    (P : BandMatrix (n + 1) L) : EuclideanSpace ℝ (Option I) :=
  WithLp.toLp 2 (fun
    | none => dimensionScaledAsymptoticCenteredSiteEntropy n P
    | some i => dimensionScaledFactorialCenteredSitePowerMoment p n P i)

variable [Fintype I]

theorem measurable_dimensionScaledAsymptoticCenteredSiteEntropyPower {L : ℕ} (p : I → ℕ) (n : ℕ) :
    Measurable (dimensionScaledAsymptoticCenteredSiteEntropyPower (L := L) p n) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Option I ↦ ℝ)).measurable.comp
  apply Measurable.of_eval
  intro i
  cases i with
  | none => exact measurable_dimensionScaledAsymptoticCenteredSiteEntropy n
  | some i =>
    exact (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable.comp
      (measurable_dimensionScaledFactorialCenteredSitePowerMoment p n)

set_option maxHeartbeats 1200000 in
theorem tendsto_asymptoticCenteredSiteEntropyPowerJointLaw_of_dimensionLimit
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (p : I → ℕ) (W L : ℕ → ℕ) (hL : ∀ n, 0 < L n)
    (M : ∀ n, ProbabilityMeasure (EigenpairMark (W n + 1) (L n)))
    {R : ∀ n, (ℂ × (Fin (L n) → ℝ)) → X} (hR : ∀ n, Measurable (R n))
    (hEntropy : Tendsto (fun n ↦ Real.sqrt ((((W n + 1) * L n : ℕ) : ℝ)) *
      (sphericalEntropyDeficitMean (W n) - sphericalEntropyDeficitLimit)) atTop (𝓝 0))
    (hPower : ∀ i, Tendsto (fun n ↦ Real.sqrt ((((W n + 1) * L n : ℕ) : ℝ)) *
      (sphericalPowerMomentMean (W n) (p i) - ((p i).factorial : ℝ))) atTop (𝓝 0))
    (hFlat : Tendsto (fun n ↦ (M n : Measure (EigenpairMark (W n + 1) (L n))).real
      {e | ∃ b, 1 < |(L n : ℝ) * markedBlockMass e.2 b - 1|}) atTop (𝓝 0))
    {Q : ProbabilityMeasure (X × EuclideanSpace ℝ (Option I))}
    (hWeak : Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (W n + 1) (L n)))
      (((hR n).comp measurable_spectralAndBlockMasses).prodMk
        ((measurable_dimensionScaledSiteEntropyPowerFluctuation p (W n)).comp measurable_snd))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (W n + 1) (L n)))
      (((hR n).comp measurable_spectralAndBlockMasses).prodMk
        ((measurable_dimensionScaledAsymptoticCenteredSiteEntropyPower p (W n)).comp measurable_snd))) atTop (𝓝 Q) := by
  let d n := Real.sqrt ((((W n + 1) * L n : ℕ) : ℝ))
  let c n := d n * (sphericalEntropyDeficitMean (W n) - sphericalEntropyDeficitLimit)
  let D n i := d n * (sphericalPowerMomentMean (W n) (p i) - ((p i).factorial : ℝ))
  let a (n : ℕ) : Option I → ℝ := fun
    | none => |c n|
    | some i => (2 : ℝ) ^ p i * |D n i|
  have ha (i : Option I) : Tendsto (fun n ↦ a n i) atTop (𝓝 0) := by
    cases i with
    | none => exact (tendsto_zero_iff_abs_tendsto_zero _).mp hEntropy
    | some i =>
      have h := ((tendsto_zero_iff_abs_tendsto_zero _).mp (hPower i)).const_mul ((2 : ℝ) ^ p i)
      rw [mul_zero] at h
      exact h
  apply tendsto_jointObservation_of_coordinateErrorEnvelope (fun n ↦ (M n : Measure _))
    (fun n ↦ (hR n).comp measurable_spectralAndBlockMasses)
    (fun n ↦ (measurable_dimensionScaledSiteEntropyPowerFluctuation p (W n)).comp measurable_snd)
    (fun n ↦ (measurable_dimensionScaledAsymptoticCenteredSiteEntropyPower p (W n)).comp measurable_snd)
      hWeak _ hFlat a ha
  apply Eventually.of_forall
  intro n
  filter_upwards with e he i
  have hFlat' b : |(L n : ℝ) * markedBlockMass e.2 b - 1| ≤ 1 :=
    le_of_not_gt fun h ↦ he ⟨b, h⟩
  cases i with
  | none =>
    let F := dimensionScaledSiteEntropyFluctuation (W n) e.2
    change |F - (F + c n)| ≤ |c n|
    rw [show F - (F + c n) = -c n by ring, abs_neg]
  | some i =>
    let B := relativeBlockPowerAverage (p i) (markedBlockMass e.2)
    let T := dimensionNormalizedMarkedSitePowerMoment (p i) e.2
    have hB := relativeBlockPowerAverage_bounds_of_flat (hL n) hFlat' (p i)
    change |d n * (T - B * sphericalPowerMomentMean (W n) (p i)) -
      d n * (T - B * ((p i).factorial : ℝ))| ≤ (2 : ℝ) ^ p i * |D n i|
    rw [show d n * (T - B * sphericalPowerMomentMean (W n) (p i)) -
      d n * (T - B * ((p i).factorial : ℝ)) = -(B * D n i) by dsimp [D]; ring,
      abs_neg, abs_mul, abs_of_nonneg hB.1]
    exact mul_le_mul_of_nonneg_right hB.2 (abs_nonneg _)

theorem theorem1_1_conditionedAsymptoticCenteredSiteEntropyPowerLimit
    {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℕ) {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (W L : ℕ → ℕ) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (hScale : Tendsto (fun n ↦ ((W n : ℝ) + 1) ^ 2 /
      (((((W n + 1) * L n) : ℕ) : ℝ) * Real.log (((((W n + 1) * L n) : ℕ) : ℝ)))) atTop atTop)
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
          ((measurable_dimensionScaledAsymptoticCenteredSiteEntropyPower p (W n)).comp measurable_snd)))
        atTop (𝓝 (H.prod (sphericalEntropyPowerGaussianLaw p))) := by
  intro _ M R hR H hWeak
  have hGrow := tendsto_widthMinusOne_of_delocalizedBlockScale W L hN hScale
  have hRatio := tendsto_blockCount_div_width_of_delocalizedBlockScale W L hN hScale
  have hFlat : Tendsto (fun n ↦ (M n : Measure (EigenpairMark (W n + 1) (L n))).real
      {e | ∃ b, 1 < |(L n : ℝ) * markedBlockMass e.2 b - 1|}) atTop (𝓝 0) :=
    tendsto_conditionedRingEigenlineBlockFlatness (fun n ↦ W n + 1) L (fun n ↦ Nat.succ_pos _) hL hN hδ hδ'
      (by simpa only [Nat.cast_add, Nat.cast_one] using hScale) hE hBulk hA hc hFloor 1 one_pos
  exact tendsto_asymptoticCenteredSiteEntropyPowerJointLaw_of_dimensionLimit p W L
    (fun n ↦ by have := hL n; omega) M hR (tendsto_sqrtDimension_mul_entropyMean_sub_limit W L hRatio)
    (fun i ↦ tendsto_sqrtDimension_sphericalPowerMomentMean_sub_factorial W L hGrow hRatio (p i))
    hFlat (theorem1_1_conditionedDimensionScaledSiteEntropyPowerLimit p W L hL hN hδ hδ' hScale E hE hBulk
      hPos hA hc hFloor hR hWeak)

end NHBandPoisson
