module

public import NHBandPoisson.DelocalizedDimensionScaledPowerMomentLimit
public import NHBandPoisson.DelocalizedSphericalMeanCorrection
public import NHBandPoisson.FactorialCenteredSitePowerMomentLimit

/-! The exact factor for each spherical mean can be replaced by its
factorial in the dimension-scale delocalized power-moment limit. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem theorem1_1_conditionedFactorialCenteredSitePowerMomentLimit
    {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℕ)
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
          ((measurable_dimensionScaledFactorialCenteredSitePowerMoment p (W n)).comp measurable_snd)))
        atTop (𝓝 (H.prod (sphericalPowerGaussianLaw p))) := by
  intro _ M R hR H hWeak
  have hGrow := tendsto_widthMinusOne_of_delocalizedBlockScale W L hN hScale
  have hRatio := tendsto_blockCount_div_width_of_delocalizedBlockScale W L hN hScale
  have hFlat : Tendsto (fun n ↦ (M n : Measure (EigenpairMark (W n + 1) (L n))).real
      {e | ∃ b, 1 < |(L n : ℝ) * markedBlockMass e.2 b - 1|}) atTop (𝓝 0) :=
    tendsto_conditionedRingEigenlineBlockFlatness (fun n ↦ W n + 1) L (fun n ↦ Nat.succ_pos _) hL hN hδ hδ'
      (by simpa only [Nat.cast_add, Nat.cast_one] using hScale) hE hBulk hA hc hFloor 1 one_pos
  exact tendsto_factorialCenteredSitePowerMomentJointLaw_of_dimensionLimit p W L
    (fun n ↦ by have := hL n; omega) M hR
    (fun i ↦ tendsto_sqrtDimension_sphericalPowerMomentMean_sub_factorial W L hGrow hRatio (p i))
    hFlat (theorem1_1_conditionedDimensionScaledSitePowerMomentLimit p W L hL hN hδ hδ' hScale E hE hBulk
      hPos hA hc hFloor hR hWeak)

end NHBandPoisson
