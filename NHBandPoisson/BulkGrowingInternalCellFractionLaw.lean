module

public import NHBandPoisson.BulkGrowingObservationCellEmpirical
public import NHBandPoisson.InternalCellFractionSampling
public import NHBandPoisson.FiniteMeasureOpenUnitProduct

/-! Uniform sites in the internal cells of a growing segment have
the same limiting length and within-cell fraction in both matrix views. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandJointInternalCellLengthFractionObservation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ)
    (A : BandMatrix W L) (v : Bool) : FiniteBorelObservation (ℝ≥0∞ × ℝ) :=
  ⟨finiteMeasureProdOpenUnit (bandJointEmpiricalObservationCellLength s z r A v).finiteMeasure⟩

theorem measurable_bandJointInternalCellLengthFractionObservation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) :
    Measurable (bandJointInternalCellLengthFractionObservation (W := W) (L := L) s z r) := by
  apply measurable_pi_iff.mpr
  intro v
  apply FiniteBorelObservation.measurable_of_measurable_underlying_measure
  have hM : Measurable (fun A : BandMatrix W L ↦
      (bandJointEmpiricalObservationCellLength s z r A v).finiteMeasure) := by
    apply Measurable.subtype_mk
    exact LocallyFiniteBorelObservation.measurable_measure.comp
      (FiniteBorelObservation.continuous_finite.measurable.comp
        ((measurable_pi_apply v).comp (measurable_bandJointEmpiricalObservationCellLength s z r)))
  exact measurable_subtype_coe.comp (measurable_finiteMeasureProdOpenUnit.comp hM)

theorem measure_bandJointInternalCellLengthFractionObservation_ofAtoms
    {W L : ℕ} (s : ℝ) (z : ℂ) {r : ℝ} (hr : 0 < r)
    (A : BandMatrix W L) (v : Bool) {I : Type*} [Fintype I] {T : I → ℝ} (hT : Injective T)
    (hObs : bandSegmentSwitchObservation s z r (cutPairView A v) = FiniteBorelObservation.ofAtoms Finset.univ T) :
    (bandJointInternalCellLengthFractionObservation s z r A v).finiteMeasure.toMeasure =
      ENNReal.ofReal (1/r) • internalGapCellReadoutOfAtoms Finset.univ T := by
  let M := (bandJointInternalBackwardGapEmpiricalObservation s z r A v).finiteMeasure
  have hM : (∫⁻ g,g ∂M.toMeasure) < ∞ :=
    (lintegral_bandJointInternalBackwardGapEmpiricalObservation_le_one s z hr A v).trans_lt ENNReal.one_lt_top
  change (weightedFiniteMeasure id M).toMeasure.prod openUnitUniform = _
  rw [weightedFiniteMeasure_toMeasure (w := id) hM]
  change (((1/r:ℝ).toNNReal • (finiteObservationBackwardGapMarks
    (bandSegmentSwitchObservation s z r (cutPairView A v))).finiteMeasure).toMeasure.withDensity id).prod
      openUnitUniform = _
  rw [FiniteMeasure.toMeasure_smul]
  change ((ENNReal.ofReal (1/r) • (finiteObservationBackwardGapMarks
    (bandSegmentSwitchObservation s z r (cutPairView A v))).finiteMeasure.toMeasure).withDensity id).prod
      openUnitUniform = _
  rw [withDensity_smul_measure,Measure.prod_smul_left,hObs,
    internalGapCellReadoutOfAtoms_eq_weightedGap_prod hT]

def jointInternalCellLengthFractionLaw (_ : Bool) : FiniteBorelObservation (ℝ≥0∞ × ℝ) :=
  ⟨⟨poissonObservationCellLengthLaw.prod openUnitUniform,inferInstance⟩⟩

theorem tendsto_bandJointInternalCellLengthFractionObservation_of_length_limit
    {W L : ℕ → ℕ} (s r : ℕ → ℝ) (z : ℕ → ℂ)
    (A : ∀ n, BandMatrix (W n) (L n))
    (h : Tendsto (fun n ↦ bandJointEmpiricalObservationCellLength (s n) (z n) (r n) (A n))
      atTop (𝓝 jointObservationCellLengthLaw)) :
    Tendsto (fun n ↦ bandJointInternalCellLengthFractionObservation (s n) (z n) (r n) (A n))
      atTop (𝓝 jointInternalCellLengthFractionLaw) := by
  apply tendsto_pi_nhds.mpr
  intro v
  apply FiniteBorelObservation.isEmbedding_finiteMeasure.isInducing.tendsto_nhds_iff.mpr
  have hF : Tendsto (fun n ↦ (bandJointEmpiricalObservationCellLength
      (s n) (z n) (r n) (A n) v).finiteMeasure) atTop
        (𝓝 ((jointObservationCellLengthLaw v).finiteMeasure)) :=
    FiniteBorelObservation.isEmbedding_finiteMeasure.continuous.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp h v)
  exact tendsto_finiteMeasureProdOpenUnit hF

set_option maxHeartbeats 12000000 in
theorem exists_bandGrowingInternalCellLengthFractionCoupling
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
          Tendsto (fun n ↦ bandJointInternalCellLengthFractionObservation (s n) (z n) (r n:ℝ) (p.2 n))
            atTop (𝓝 jointInternalCellLengthFractionLaw) := by
  intro s
  obtain ⟨r,hR₀,hR,hPhys,P,hTarget,hSource,hLimit⟩ :=
    exists_bandGrowingEmpiricalObservationCellLengthCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  exact ⟨r,hR₀,hR,hPhys,P,hTarget,hSource,hLimit.mono fun p hp ↦
    tendsto_bandJointInternalCellLengthFractionObservation_of_length_limit s (fun n ↦ r n) z (fun n ↦ p.2 n) hp.2⟩

def bandJointInternalCellLengthFractionLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) :
    ProbabilityMeasure (Bool → FiniteBorelObservation (ℝ≥0∞ × ℝ)) :=
  observationLaw (matrixLaw W L) (measurable_bandJointInternalCellLengthFractionObservation s z r)

set_option maxHeartbeats 12000000 in
theorem exists_tendsto_bandGrowingInternalCellLengthFractionLaw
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
      Tendsto (fun n ↦ bandJointInternalCellLengthFractionLaw (W := W n) (L := L n)
        (s n) (z n) (r n:ℝ)) atTop (𝓝 (diracProba jointInternalCellLengthFractionLaw)) := by
  intro s
  obtain ⟨r,hR₀,hR,hPhys,P,hTarget,hSource,hAS⟩ :=
    exists_bandGrowingInternalCellLengthFractionCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  refine ⟨r,hR₀,hR,hPhys,?_⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let π (n : ℕ) (p : Ω) := p.2 n
  let X (n : ℕ) := bandJointInternalCellLengthFractionObservation (W := W n) (L := L n) (s n) (z n) (r n:ℝ)
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hX n : Measurable (X n) := measurable_bandJointInternalCellLengthFractionObservation _ _ _
  have hm : Measurable (fun _ : Ω ↦ jointInternalCellLengthFractionLaw) := measurable_const
  have h := tendsto_observationLaw_of_ae_tendsto P (fun n ↦ (hX n).comp (hπ n)) hm hAS
  have he : observationLaw P hm = diracProba jointInternalCellLengthFractionLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (fun _ : Ω ↦ jointInternalCellLengthFractionLaw) = Measure.dirac _
    simp
  rw [he] at h
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change P.map (X n ∘ π n) = (matrixLaw (W n) (L n)).map (X n)
  rw [← Measure.map_map (hX n) (hπ n),hSource]

end NHBandPoisson
