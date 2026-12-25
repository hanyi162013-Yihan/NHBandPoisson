module

public import NHBandPoisson.BulkCenteredSpaceTimeEmpiricalObservation
public import NHBandPoisson.AlmostSureObservationDiagonal
public import NHBandPoisson.BulkGrowingSwitchCountFamily

/-! Both matrix views have the same limiting joint empirical measure of
switch fractions and displacements along deterministic growing unfolded segments of shrinking
physical length. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

set_option synthInstance.maxSize 1024

def bandJointCenteredSpaceTimeEmpiricalObservation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ)
    (A : BandMatrix W L) (v : Bool) : FiniteBorelObservation SegmentSwitchMark :=
  bandCenteredSpaceTimeEmpiricalObservation s z r (cutPairView A v)

theorem measurable_bandJointCenteredSpaceTimeEmpiricalObservation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) :
    Measurable (bandJointCenteredSpaceTimeEmpiricalObservation (W := W) (L := L) s z r) :=
  measurable_pi_iff.mpr fun v ↦ (measurable_bandCenteredSpaceTimeEmpiricalObservation s z r).comp
    (measurable_cutPairView W L v)

def jointCenteredSwitchSpaceTimeIntensity (_ : Bool) : FiniteBorelObservation SegmentSwitchMark :=
  ⟨centeredSwitchSpaceTimeIntensity⟩

set_option maxHeartbeats 23000000 in
theorem exists_bandGrowingCenteredSpaceTimeEmpiricalCoupling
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
        ∀ᵐ p ∂P, Tendsto (fun n ↦ bandJointCenteredSpaceTimeEmpiricalObservation (s n) (z n) (r n:ℝ)
          (p.2 n)) atTop (𝓝 jointCenteredSwitchSpaceTimeIntensity) := by
  intro s
  obtain ⟨P,hTarget,hSource,hAS⟩ := hOrder δ hδ hδ' W L hW hL hN hScale z hz
  have hS : Tendsto s atTop atTop := tendsto_bulkMeanUnfoldingScale_atTop W L z hN hDensity
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.measurable.aemeasurable).mp (hτ.map_eq.symm ▸ inferInstance)
  let X (r : ℝ) (n : ℕ) (p : Ω) := bandJointCenteredSpaceTimeEmpiricalObservation (s n) (z n) r (p.2 n)
  let Z (r : ℝ) (p : Ω) (_ : Bool) := poissonCenteredSpaceTimeEmpiricalObservation r (τ p)
  have hX r n : Measurable (X r n) :=
    (measurable_bandJointCenteredSpaceTimeEmpiricalObservation _ _ _).comp ((measurable_pi_apply n).comp measurable_snd)
  have hZ r : Measurable (Z r) :=
    measurable_pi_iff.mpr fun _ ↦ (measurable_poissonCenteredSpaceTimeEmpiricalObservation _).comp hτ.measurable
  have hNear r (hr : 0 < r) : ∀ᵐ p ∂P, Tendsto (fun n ↦ X r n p) atTop (𝓝 (Z r p)) :=
    ae_bandCenteredSpaceTimeEmpiricalObservation_on_orderedCoupling W L s z hN P hTarget hAS hr
  have hPoisson : ∀ᵐ p ∂P, Tendsto (fun r ↦ Z r p) atTop (𝓝 jointCenteredSwitchSpaceTimeIntensity) := by
    filter_upwards [hτ.quasiMeasurePreserving.ae ae_tendsto_poissonCenteredSpaceTimeEmpiricalObservation] with p hp
    exact tendsto_pi_nhds.mpr fun _ ↦ hp
  obtain ⟨r,hR₀,hR,hPhys,hLimit⟩ := exists_ae_tendsto_growing_observations P s hS
    (fun _ ↦ Real.sqrt_nonneg _) hX hZ hNear hPoisson
  exact ⟨r,hR₀,hR,hPhys,P,hTarget,hSource,hLimit⟩

def bandJointCenteredSpaceTimeEmpiricalLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) :
    ProbabilityMeasure (Bool → FiniteBorelObservation SegmentSwitchMark) :=
  observationLaw (matrixLaw W L) (measurable_bandJointCenteredSpaceTimeEmpiricalObservation s z r)

set_option maxHeartbeats 18000000 in
theorem exists_tendsto_bandGrowingCenteredSpaceTimeEmpiricalLaw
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
      Tendsto (fun n ↦ bandJointCenteredSpaceTimeEmpiricalLaw (W := W n) (L := L n) (s n) (z n) (r n:ℝ))
        atTop (𝓝 (diracProba jointCenteredSwitchSpaceTimeIntensity)) := by
  intro s
  obtain ⟨r,hR₀,hR,hShrink,P,hTarget,hSource,hAS⟩ :=
    exists_bandGrowingCenteredSpaceTimeEmpiricalCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  refine ⟨r,hR₀,hR,hShrink,?_⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let π (n : ℕ) (p : Ω) := p.2 n
  let X (n : ℕ) := bandJointCenteredSpaceTimeEmpiricalObservation (W := W n) (L := L n) (s n) (z n) (r n:ℝ)
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hX n : Measurable (X n) := measurable_bandJointCenteredSpaceTimeEmpiricalObservation _ _ _
  have hm : Measurable (fun _ : Ω ↦ jointCenteredSwitchSpaceTimeIntensity) := measurable_const
  have h := tendsto_observationLaw_of_ae_tendsto P (fun n ↦ (hX n).comp (hπ n)) hm hAS
  have hr : observationLaw P hm = diracProba jointCenteredSwitchSpaceTimeIntensity := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (fun _ : Ω ↦ jointCenteredSwitchSpaceTimeIntensity) = Measure.dirac _
    simp
  rw [hr] at h
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change P.map (X n ∘ π n) = (matrixLaw (W n) (L n)).map (X n)
  rw [← Measure.map_map (hX n) (hπ n),hSource]

end NHBandPoisson
