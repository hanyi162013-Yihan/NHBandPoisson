module

public import NHBandPoisson.BulkGrowingBackwardGapLaw
public import NHBandPoisson.FiniteBackwardGapLengthBound
public import NHBandPoisson.LengthWeightedFiniteMeasure

/-! The empirical length-weighted measures of internal switch cells
converge on the same growing matrix schedule as the gap measures. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandJointEmpiricalObservationCellLength {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ)
    (A : BandMatrix W L) (v : Bool) : FiniteBorelObservation ℝ≥0∞ :=
  ⟨weightedFiniteMeasure id (bandJointInternalBackwardGapEmpiricalObservation s z r A v).finiteMeasure⟩

theorem measurable_bandJointEmpiricalObservationCellLength {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) :
    Measurable (bandJointEmpiricalObservationCellLength (W := W) (L := L) s z r) := by
  apply measurable_pi_iff.mpr
  intro v
  apply FiniteBorelObservation.measurable_of_measurable_underlying_measure
  have hM : Measurable (fun A : BandMatrix W L ↦
      (bandJointInternalBackwardGapEmpiricalObservation s z r A v).finiteMeasure) := by
    apply Measurable.subtype_mk
    exact LocallyFiniteBorelObservation.measurable_measure.comp
      (FiniteBorelObservation.continuous_finite.measurable.comp
        ((measurable_pi_apply v).comp (measurable_bandJointInternalBackwardGapEmpiricalObservation s z r)))
  exact measurable_subtype_coe.comp ((measurable_weightedFiniteMeasure measurable_id).comp hM)

def jointObservationCellLengthLaw (_ : Bool) : FiniteBorelObservation ℝ≥0∞ :=
  ⟨⟨poissonObservationCellLengthLaw,inferInstance⟩⟩

theorem tendsto_bandJointEmpiricalObservationCellLength_of_gap_limit
    {W L : ℕ → ℕ} (s r : ℕ → ℝ) (z : ℕ → ℂ) (hr : ∀ n, 0 < r n)
    (A : ∀ n, BandMatrix (W n) (L n))
    (h : Tendsto (fun n ↦ bandJointInternalBackwardGapEmpiricalObservation (s n) (z n) (r n) (A n))
      atTop (𝓝 jointBackwardGapIntensity)) :
    Tendsto (fun n ↦ bandJointEmpiricalObservationCellLength (s n) (z n) (r n) (A n))
      atTop (𝓝 jointObservationCellLengthLaw) := by
  have hMass : (∫⁻ g, g ∂poissonBackwardGapIntensityFinite.toMeasure) = 1 :=
    lintegral_poissonBackwardGapIntensity_gap
  have hFin : (∫⁻ g, g ∂poissonBackwardGapIntensityFinite.toMeasure) < ∞ :=
    hMass.trans_lt ENNReal.one_lt_top
  have hLimit : weightedFiniteMeasure id poissonBackwardGapIntensityFinite =
      (jointObservationCellLengthLaw false).finiteMeasure := by
    apply FiniteMeasure.toMeasure_injective
    exact weightedFiniteMeasure_toMeasure (w := id) hFin
  apply tendsto_pi_nhds.mpr
  intro v
  apply FiniteBorelObservation.isEmbedding_finiteMeasure.isInducing.tendsto_nhds_iff.mpr
  have hV : Tendsto (fun n ↦ (bandJointInternalBackwardGapEmpiricalObservation
      (s n) (z n) (r n) (A n) v).finiteMeasure) atTop (𝓝 poissonBackwardGapIntensityFinite) :=
    FiniteBorelObservation.isEmbedding_finiteMeasure.continuous.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp h v)
  have hWeight := tendsto_lengthWeightedFiniteMeasure hV hFin
    (fun n ↦ (lintegral_bandJointInternalBackwardGapEmpiricalObservation_le_one
      (s n) (z n) (hr n) (A n) v).trans_eq hMass.symm)
  rwa [hLimit] at hWeight

set_option maxHeartbeats 12000000 in
theorem exists_bandGrowingEmpiricalObservationCellLengthCoupling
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
          Tendsto (fun n ↦ bandJointInternalBackwardGapEmpiricalObservation (s n) (z n) (r n:ℝ) (p.2 n))
            atTop (𝓝 jointBackwardGapIntensity) ∧
          Tendsto (fun n ↦ bandJointEmpiricalObservationCellLength (s n) (z n) (r n:ℝ) (p.2 n))
            atTop (𝓝 jointObservationCellLengthLaw) := by
  intro s
  obtain ⟨r,hR₀,hR,hPhys,P,hTarget,hSource,hLimit⟩ :=
    exists_bandGrowingBackwardGapEmpiricalCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  exact ⟨r,hR₀,hR,hPhys,P,hTarget,hSource,hLimit.mono fun p hp ↦
    ⟨hp.1,tendsto_bandJointEmpiricalObservationCellLength_of_gap_limit s (fun n ↦ r n) z
      (fun n ↦ by exact_mod_cast hR₀ n) (fun n ↦ p.2 n) hp.1⟩⟩

def bandJointEmpiricalObservationCellLengthLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) :
    ProbabilityMeasure (Bool → FiniteBorelObservation ℝ≥0∞) :=
  observationLaw (matrixLaw W L) (measurable_bandJointEmpiricalObservationCellLength s z r)

set_option maxHeartbeats 12000000 in
theorem exists_tendsto_bandGrowingEmpiricalObservationCellLengthLaw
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
      Tendsto (fun n ↦ bandJointEmpiricalObservationCellLengthLaw (W := W n) (L := L n)
        (s n) (z n) (r n:ℝ)) atTop (𝓝 (diracProba jointObservationCellLengthLaw)) := by
  intro s
  obtain ⟨r,hR₀,hR,hPhys,P,hTarget,hSource,hAS⟩ :=
    exists_bandGrowingEmpiricalObservationCellLengthCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  refine ⟨r,hR₀,hR,hPhys,?_⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let π (n : ℕ) (p : Ω) := p.2 n
  let X (n : ℕ) := bandJointEmpiricalObservationCellLength (W := W n) (L := L n) (s n) (z n) (r n:ℝ)
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hX n : Measurable (X n) := measurable_bandJointEmpiricalObservationCellLength _ _ _
  have hm : Measurable (fun _ : Ω ↦ jointObservationCellLengthLaw) := measurable_const
  have h := tendsto_observationLaw_of_ae_tendsto P (fun n ↦ (hX n).comp (hπ n)) hm (hAS.mono fun _ hp ↦ hp.2)
  have he : observationLaw P hm = diracProba jointObservationCellLengthLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (fun _ : Ω ↦ jointObservationCellLengthLaw) = Measure.dirac _
    simp
  rw [he] at h
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change P.map (X n ∘ π n) = (matrixLaw (W n) (L n)).map (X n)
  rw [← Measure.map_map (hX n) (hπ n),hSource]

end NHBandPoisson
