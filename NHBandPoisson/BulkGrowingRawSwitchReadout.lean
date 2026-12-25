module

public import NHBandPoisson.AlmostSureObservationLawComparison
public import NHBandPoisson.BulkGrowingRawSwitchProfile
public import NHBandPoisson.PoissonSwitchFunctionalGaussianLimit

/-! Readouts that are stable under uniform approximation inherit
weak limits from the interpolated path law. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem tendsto_rawSwitchReadoutLaw_of_coupledUniformApproximation
    {Ω Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → State} (hτ : MeasurePreserving τ P law) {r : ℕ → ℕ} (hR : Tendsto r atTop atTop)
    {Z : ℕ → Ω → Bool → unitInterval → ℝ} {R : (Bool → unitInterval → ℝ) → Y}
    {T : C(unitInterval, ℝ) → Y} (hT : Continuous T) (hZ : ∀ n, Measurable (fun p ↦ R (Z n p)))
    (hStable : ∀ ε > (0:ℝ), ∃ η > (0:ℝ), ∀ (g : Bool → unitInterval → ℝ) (f : C(unitInterval, ℝ)),
      (∀ v t, |g v t-f t| < η) → dist (T f) (R g) < ε)
    (hApprox : ∀ᵐ p ∂P, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ (v : Bool) (t : unitInterval),
      |Z n p v t-poissonInterpolatedCenteredSwitchPath (r n) (τ p) t| < ε) :
    Tendsto (fun n ↦ observationLaw P (hZ n)) atTop (𝓝 (poissonSwitchBrownianPathLaw.map T)) := by
  let F (n : ℕ) := poissonInterpolatedCenteredSwitchPath (r n)
  have hF n : Measurable (F n) := measurable_poissonInterpolatedCenteredSwitchPath (r n)
  have hFP n : Measurable ((T ∘ F n) ∘ τ) := (hT.measurable.comp (hF n)).comp hτ.measurable
  have hLaw : Tendsto (fun n ↦ observationLaw P (hFP n)) atTop (𝓝 (poissonSwitchBrownianPathLaw.map T)) := by
    have h := (ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp
      (tendsto_poissonInterpolatedCenteredSwitchPathLaw.comp hR)
    refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (law.map (F n)).map T = P.map ((T ∘ F n) ∘ τ)
    rw [← Measure.map_map (hT.measurable.comp (hF n)) hτ.measurable,hτ.map_eq,
      Measure.map_map hT.measurable (hF n)]
  refine tendsto_observationLaw_of_ae_eventually_dist_lt P hFP hZ ?_ hLaw
  filter_upwards [hApprox] with p hp
  intro ε hε
  obtain ⟨η,hη,hCl⟩ := hStable ε hε
  filter_upwards [hp η hη] with n hn
  exact hCl _ _ hn

set_option maxHeartbeats 9000000 in
theorem exists_tendsto_bandGrowingRawSwitchReadoutLaw
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (R : (Bool → unitInterval → ℝ) → Y) (T : C(unitInterval, ℝ) → Y) (hT : Continuous T)
    (hRead : ∀ (W L : ℕ) (s : ℝ) (z : ℂ) (r : ℕ),
      Measurable (fun A : BandMatrix W L ↦ R (bandJointRawCenteredSwitchProfile s z r A)))
    (hStable : ∀ ε > (0:ℝ), ∃ η > (0:ℝ), ∀ (g : Bool → unitInterval → ℝ) (f : C(unitInterval, ℝ)),
      (∀ v t, |g v t-f t| < η) → dist (T f) (R g) < ε)
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (hDensity : ∃ c > (0:ℝ), ∀ n, c ≤ bulkMeanDensityLimit (W n) (z n)) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ r : ℕ → ℕ, (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun n ↦ (r n:ℝ)/s n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n)) (hRead (W n) (L n) (s n) (z n) (r n)))
        atTop (𝓝 (poissonSwitchBrownianPathLaw.map T)) := by
  intro s
  obtain ⟨r,hR₀,hR,hShrink,P,hTarget,hSource,hApprox⟩ :=
    exists_bandGrowingRawSwitchProfileApproximationCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  refine ⟨r,hR₀,hR,hShrink,?_⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  let π (n : ℕ) (p : Ω) := p.2 n
  let G (n : ℕ) (A : BandMatrix (W n) (L n)) := R (bandJointRawCenteredSwitchProfile (s n) (z n) (r n) A)
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hG n : Measurable (G n) := hRead _ _ _ _ _
  have h := tendsto_rawSwitchReadoutLaw_of_coupledUniformApproximation P hτ hR hT
    (fun n ↦ (hG n).comp (hπ n)) hStable (hApprox.mono fun _ hp ↦ hp.2)
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change P.map (G n ∘ π n) = (matrixLaw (W n) (L n)).map (G n)
  rw [← Measure.map_map (hG n) (hπ n),hSource]

end NHBandPoisson
