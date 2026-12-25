module

public import NHBandPoisson.NormalizedBandSwitchMeasure
public import NHBandPoisson.FiniteMeasureUnitIntervalWeakLimit
public import NHBandPoisson.WeakObservationLawStability
public import Mathlib.MeasureTheory.Measure.DiracProba

/-! The empirical switch measures of the ring and its open cut tend
jointly to the deterministic uniform intensity on the unit interval. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

open PlanarPoissonSample

def bandJointNormalizedSwitchObservation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ)
    (A : BandMatrix W L) (v : Bool) : FiniteBorelObservation ℝ :=
  normalizedBandSwitchObservation s z r (cutPairView A v)

theorem measurable_bandJointNormalizedSwitchObservation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) :
    Measurable (bandJointNormalizedSwitchObservation (W := W) (L := L) s z r) :=
  measurable_pi_iff.mpr fun v ↦
    (measurable_normalizedBandSwitchObservation s z r).comp (measurable_cutPairView W L v)

def jointUnitIntervalSwitchIntensity (_ : Bool) : FiniteBorelObservation ℝ :=
  ⟨unitIntervalSwitchIntensity⟩

set_option maxHeartbeats 12000000 in
theorem exists_bandGrowingSwitchEmpiricalMeasureCoupling
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (hDensity : ∃ c > (0:ℝ), ∀ n, c ≤ bulkMeanDensityLimit (W n) (z n)) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ r : ℕ → ℕ, (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun n ↦ (r n:ℝ)/s n) atTop (𝓝 0) ∧
      ∃ P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
        P.map Prod.fst = law.prod openUnitUniform ∧
        (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
        ∀ᵐ p ∂P,
          Tendsto (fun n ↦ bandJointNormalizedSwitchObservation (s n) (z n) (r n:ℝ) (p.2 n))
            atTop (𝓝 jointUnitIntervalSwitchIntensity) := by
  intro s
  obtain ⟨r,hR₀,hR,hShrink,P,hTarget,hSource,hProf⟩ :=
    exists_bandGrowingSwitchProfileCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  refine ⟨r,hR₀,hR,hShrink,P,hTarget,hSource,?_⟩
  filter_upwards [hProf] with p ⟨hFin,hUniform⟩
  apply tendsto_pi_nhds.mpr
  intro v
  apply FiniteBorelObservation.isEmbedding_finiteMeasure.isInducing.tendsto_nhds_iff.mpr
  let A (n : ℕ) := cutPairView (p.2 n) v
  let M (n : ℕ) := (normalizedBandSwitchObservation (s n) (z n) (r n:ℝ) (A n)).finiteMeasure
  change Tendsto M atTop (𝓝 unitIntervalSwitchIntensity)
  have hr (n : ℕ) : 0 < (r n:ℝ) := by exact_mod_cast hR₀ n
  apply tendsto_finiteMeasure_of_unitInterval_Iio
    (fun n ↦ normalizedBandSwitchObservation_measure_compl_Ico_zero (s n) (z n) (hr n) (A n))
    unitIntervalSwitchIntensity_measure_compl_Ico_zero
  intro t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hFin,hUniform ε hε] with n hn hN
  rw [Real.dist_eq,normalizedBandSwitchObservation_real_Iio (s n) (z n) (hr n) (A n) ht (hn v),
    unitIntervalSwitchIntensity_real_Iio ht]
  exact hN v t ht

def bandJointNormalizedSwitchLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) :
    ProbabilityMeasure (Bool → FiniteBorelObservation ℝ) :=
  observationLaw (matrixLaw W L) (measurable_bandJointNormalizedSwitchObservation s z r)

set_option maxHeartbeats 13000000 in
theorem exists_tendsto_bandGrowingSwitchEmpiricalLaw
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (hDensity : ∃ c > (0:ℝ), ∀ n, c ≤ bulkMeanDensityLimit (W n) (z n)) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ r : ℕ → ℕ, (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun n ↦ (r n:ℝ)/s n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ bandJointNormalizedSwitchLaw (W := W n) (L := L n) (s n) (z n) (r n:ℝ))
        atTop (𝓝 (diracProba jointUnitIntervalSwitchIntensity)) := by
  intro s
  obtain ⟨r,hR₀,hR,hShrink,P,hTarget,hSource,hAS⟩ :=
    exists_bandGrowingSwitchEmpiricalMeasureCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  refine ⟨r,hR₀,hR,hShrink,?_⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let π (n : ℕ) (p : Ω) := p.2 n
  let X (n : ℕ) := bandJointNormalizedSwitchObservation (W := W n) (L := L n) (s n) (z n) (r n:ℝ)
  have hπ (n : ℕ) : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hX (n : ℕ) : Measurable (X n) := measurable_bandJointNormalizedSwitchObservation _ _ _
  have hm : Measurable (fun _ : Ω ↦ jointUnitIntervalSwitchIntensity) := measurable_const
  have h := tendsto_observationLaw_of_ae_tendsto P (fun n ↦ (hX n).comp (hπ n)) hm hAS
  have hr : observationLaw P hm = diracProba jointUnitIntervalSwitchIntensity := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (fun _ : Ω ↦ jointUnitIntervalSwitchIntensity) = Measure.dirac _
    simp
  rw [hr] at h
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change P.map (X n ∘ π n) = (matrixLaw (W n) (L n)).map (X n)
  rw [← Measure.map_map (hX n) (hπ n),hSource]

end NHBandPoisson
