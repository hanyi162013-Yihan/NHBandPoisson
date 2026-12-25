module

public import NHBandPoisson.DelocalizedDimensionScaledSiteEntropyLimit
public import NHBandPoisson.DelocalizedSphericalMeanCorrection

/-! The exact spherical entropy center can be replaced by its
limit under the ordinary delocalized block scale. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_sqrtDimension_mul_entropyMean_sub_limit (W L : ℕ → ℕ)
    (hRatio : Tendsto (fun n ↦ (L n : ℝ) / ((W n : ℝ) + 1)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ)) *
      (sphericalEntropyDeficitMean (W n) - sphericalEntropyDeficitLimit)) atTop (𝓝 0) := by
  have hS : Tendsto (fun n ↦ Real.sqrt ((L n : ℝ) / ((W n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hRatio
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hS
  simp only [Function.comp_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ)) * (((W n + 1 : ℕ) : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_left (abs_sphericalEntropyDeficitMean_sub_limit_le_inv (W n)) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← div_eq_mul_inv, sqrt_dimension_div_width (W n + 1) (L n) (Nat.succ_pos _), Nat.cast_add, Nat.cast_one]

def dimensionScaledAsymptoticCenteredSiteEntropy {L : ℕ} (n : ℕ) (P : BandMatrix (n + 1) L) : ℝ :=
  dimensionScaledSiteEntropyFluctuation n P + Real.sqrt ((((n + 1) * L : ℕ) : ℝ)) *
    (sphericalEntropyDeficitMean n - sphericalEntropyDeficitLimit)

theorem measurable_dimensionScaledAsymptoticCenteredSiteEntropy {L : ℕ} (n : ℕ) :
    Measurable (dimensionScaledAsymptoticCenteredSiteEntropy (L := L) n) :=
  (measurable_dimensionScaledSiteEntropyFluctuation n).add_const _

theorem dimensionScaledAsymptoticCenteredSiteEntropy_eq {L : ℕ} (n : ℕ) (P : BandMatrix (n + 1) L) :
    dimensionScaledAsymptoticCenteredSiteEntropy n P =
      Real.sqrt ((((n + 1) * L : ℕ) : ℝ)) *
        (markedSiteEntropyDeficit P - sphericalEntropyDeficit (markedBlockMass P) - sphericalEntropyDeficitLimit) := by
  unfold dimensionScaledAsymptoticCenteredSiteEntropy dimensionScaledSiteEntropyFluctuation
  ring

set_option maxHeartbeats 1700000 in
theorem theorem1_1_conditionedAsymptoticCenteredSiteEntropyLimit
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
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
          ((measurable_dimensionScaledAsymptoticCenteredSiteEntropy (W n)).comp measurable_snd)))
        atTop (𝓝 (H.prod sphericalEntropyGaussianLaw)) := by
  intro _ M R hR H hWeak
  have hExact := theorem1_1_conditionedDimensionScaledSiteEntropyLimit W L hL hN hδ hδ' hScale
    E hE hBulk hPos hA hc hFloor hR hWeak
  let μ n := (M n : Measure (EigenpairMark (W n + 1) (L n)))
  let J n (e : EigenpairMark (W n + 1) (L n)) := R n (spectralAndBlockMasses e)
  let F n (e : EigenpairMark (W n + 1) (L n)) := (J n e, dimensionScaledSiteEntropyFluctuation (W n) e.2)
  let G n (e : EigenpairMark (W n + 1) (L n)) := (J n e, dimensionScaledAsymptoticCenteredSiteEntropy (W n) e.2)
  let d n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ)) * (sphericalEntropyDeficitMean (W n) - sphericalEntropyDeficitLimit)
  have hJ n : Measurable (J n) := (hR n).comp measurable_spectralAndBlockMasses
  have hF n : Measurable (F n) := (hJ n).prodMk ((measurable_dimensionScaledSiteEntropyFluctuation (W n)).comp measurable_snd)
  have hG n : Measurable (G n) := (hJ n).prodMk
    ((measurable_dimensionScaledAsymptoticCenteredSiteEntropy (W n)).comp measurable_snd)
  have hD : Tendsto (fun n ↦ |d n|) atTop (𝓝 0) := by
    have h := tendsto_sqrtDimension_mul_entropyMean_sub_limit W L
      (tendsto_blockCount_div_width_of_delocalizedBlockScale W L hN hScale)
    exact (tendsto_zero_iff_abs_tendsto_zero _).mp h
  apply tendsto_observationLaw_of_dist_tendsto_zero μ hF hG hExact
  intro ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [hD.eventually (gt_mem_nhds hε)] with n hn
  have hDist (e : EigenpairMark (W n + 1) (L n)) : dist (F n e) (G n e) = |d n| := by
    rw [Prod.dist_eq, Real.dist_eq]
    change max (dist (J n e) (J n e)) |(F n e).2 - (G n e).2| = _
    rw [dist_self, max_eq_right (abs_nonneg _), abs_sub_comm]
    change |(F n e).2 + d n - (F n e).2| = _
    rw [add_sub_cancel_left]
  have hSet : {e | ε < dist (F n e) (G n e)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    exact (not_lt_of_ge hn.le) (by simpa only [mem_ofPred_eq, hDist] using he)
  rw [hSet]
  exact measureReal_empty.symm

end NHBandPoisson
