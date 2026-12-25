module

public import NHBandPoisson.DelocalizedFactorialCenteredPowerMomentLimit
public import NHBandPoisson.DelocalizedConditionedMassRange
public import NHBandPoisson.RawFactorialCenteredSitePowerMoments

/-! At the stronger delocalized bandwidth scale a raw normalized site
power sum can be centered at the factorial at square-root dimension
scale, jointly with the observed geometry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem theorem1_1_conditionedRawFactorialCenteredSitePowerMomentLimit
    {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℕ)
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
          ((measurable_dimensionScaledRawFactorialCenteredSitePowerMoment p (W n)).comp measurable_snd)))
        atTop (𝓝 (H.prod (sphericalPowerGaussianLaw p))) := by
  intro _ M R hR H hWeak
  have hL₀ n : 0 < L n := by have := hL n; omega
  have hScale := tendsto_delocalizedBlockScale_of_quadraticBiasScale W L hL₀ hN hFast
  obtain ⟨C, hC, hFlat⟩ := exists_delocalizedBlockMassTolerance_for_conditionedRingEigenline W L hL hN
    hδ hδ' hScale hE hBulk hA hc hFloor
  let η n := delocalizedBlockMassTolerance C (W n + 1) (L n)
  have hη n : 0 ≤ η n := delocalizedBlockMassTolerance_nonneg C hC.le _ _
  obtain ⟨hηZero, hηRate⟩ := tendsto_delocalizedBlockMassTolerance_and_scaled_square
    (fun n ↦ W n + 1) L (fun n ↦ Nat.succ_pos _) hL₀ hFast hC.le
  have hM n : ∀ᵐ e ∂(M n : Measure (EigenpairMark (W n + 1) (L n))),
      (∑ b, markedBlockMass e.2 b) = 1 := by
    apply cond_absolutelyContinuous.ae_le
    filter_upwards [ae_rightEigenpairIntensity_positiveBlockProjector (Nat.succ_pos _) (hL n)] with e he
    obtain ⟨v, hv, hP⟩ := he.1
    rw [← hP]
    simp only [markedBlockMass_lineProjector]
    exact hv
  exact tendsto_rawFactorialCenteredSitePowerMomentJointLaw_of_profileBias p W L hL₀
    M hR hM η hη (hηZero.eventually_le_const zero_lt_one) hηRate hFlat
    (theorem1_1_conditionedFactorialCenteredSitePowerMomentLimit p W L hL hN hδ hδ' hScale E hE hBulk
      hPos hA hc hFloor hR hWeak)

end NHBandPoisson
