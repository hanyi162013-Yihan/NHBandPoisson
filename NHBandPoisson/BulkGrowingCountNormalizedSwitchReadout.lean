module

public import NHBandPoisson.BulkGrowingRawSwitchReadout
public import NHBandPoisson.BulkGrowingRawSwitchRateCoupling

/-! A uniformly stable scalar readout in each view can be divided by
the square root of that view's observed switch count rate. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

set_option maxHeartbeats 9000000 in
theorem exists_tendsto_bandGrowingCountNormalizedRawSwitchReadoutLaw_smul
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    (R : (Bool → unitInterval → ℝ) → Bool → X) (T : C(unitInterval, ℝ) → Bool → X) (hT : Continuous T)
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
      Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n))
        (measurable_coord_invSqrt_smul_observation (hRead (W n) (L n) (s n) (z n) (r n))
          (measurable_bandSwitchCountRealRate (s n) (z n) (r n))))
        atTop (𝓝 ((poissonSwitchBrownianPathLaw.map T).map
          (fun x (v : Bool) ↦ (Real.sqrt (4/Real.pi))⁻¹ • x v))) := by
  intro s
  obtain ⟨r,hR₀,hR,hShrink,P,hTarget,hSource,hApprox⟩ :=
    exists_bandGrowingRawSwitchProfileApproximationCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  refine ⟨r,hR₀,hR,hShrink,?_⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  let π (n : ℕ) (p : Ω) := p.2 n
  let F (n : ℕ) (A : BandMatrix (W n) (L n)) := R (bandJointRawCenteredSwitchProfile (s n) (z n) (r n) A)
  let G (n : ℕ) := bandSwitchCountRealRate (W:=W n) (L:=L n) (s n) (z n) (r n)
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hF n : Measurable (F n) := hRead _ _ _ _ _
  have hG n : Measurable (G n) := measurable_bandSwitchCountRealRate _ _ _
  have hRaw := tendsto_rawSwitchReadoutLaw_of_coupledUniformApproximation P hτ hR hT
    (fun n ↦ (hF n).comp (hπ n)) hStable (hApprox.mono fun _ hp ↦ hp.2)
  have hRate := ae_tendsto_bandSwitchCountRealRate_of_rawCoupling P hτ W L r s z π hR
    (hApprox.mono fun _ hp ↦ hp.2)
  have h := tendsto_observationLaw_coord_invSqrt_smul_of_ae_tendsto_rate P (fun n ↦ (hF n).comp (hπ n))
    (fun n ↦ (hG n).comp (hπ n)) (c:=4/Real.pi) (by positivity) hRate hRaw
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let K (A : BandMatrix (W n) (L n)) (v : Bool) := (Real.sqrt (G n A v))⁻¹ • F n A v
  have hK : Measurable K := measurable_coord_invSqrt_smul_observation (hF n) (hG n)
  change P.map (K ∘ π n) = (matrixLaw (W n) (L n)).map K
  rw [← Measure.map_map hK (hπ n),hSource]

set_option maxHeartbeats 9000000 in
theorem exists_tendsto_bandGrowingCountNormalizedRawSwitchReadoutLaw
    (R : (Bool → unitInterval → ℝ) → Bool → ℝ) (T : C(unitInterval, ℝ) → Bool → ℝ) (hT : Continuous T)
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
      Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n))
        (measurable_coord_invSqrt_mul_observation (hRead (W n) (L n) (s n) (z n) (r n))
          (measurable_bandSwitchCountRealRate (s n) (z n) (r n))))
        atTop (𝓝 ((poissonSwitchBrownianPathLaw.map T).map
          (fun x (v : Bool) ↦ (Real.sqrt (4/Real.pi))⁻¹*x v))) :=
  exists_tendsto_bandGrowingCountNormalizedRawSwitchReadoutLaw_smul R T hT hRead hStable
    hOrder hδ hδ' W L hW hL hN hScale z hz hDensity

end NHBandPoisson
