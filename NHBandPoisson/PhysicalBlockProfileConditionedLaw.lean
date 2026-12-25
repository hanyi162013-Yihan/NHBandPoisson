module

public import NHBandPoisson.PhysicalBlockProfileBorelCoupling

/-! The joint block-profile law persists when a bounded Borel spectral
window is conditioned to contain a prescribed number of eigenvalues. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal symmDiff

namespace NHBandPoisson

def BulkPhysicalBlockProfileConditionedLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      ∀ (B : Set ℂ), MeasurableSet B → Bornology.IsBounded B → 0 < volume.real B → ∀ m : ℕ,
        let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
        (∀ᶠ n in atTop, 0 < (matrixLaw (W n) (L n)).real (scaledSpectralCountEvent (s n) (z n) B m)) ∧
        Tendsto (fun n ↦ conditionedObservationLaw (matrixLaw (W n) (L n))
          (measurable_periodicBlockProfileJointObservation (s n) (z n))
          (scaledSpectralCountEvent (s n) (z n) B m)) atTop
          (𝓝 (conditionedObservationLaw MarkedPoissonSample.law
            measurable_markedPoissonBlockProfileJointObservation (poissonSpectralCountEvent B m)))

theorem bulkPhysicalBlockProfileConditionedLaw_of_borelCoupling
    (hCoupling : BulkPhysicalBlockProfileBorelCoupling) : BulkPhysicalBlockProfileConditionedLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb hArea m s
  obtain ⟨P, hTarget, hMatrix, hAS⟩ :=
    hCoupling δ hδ hδ' W L hW hL hN hScale z hz (fun _ ↦ B) (fun _ ↦ hB) (fun _ ↦ hBb)
  let τ (p : WholeLocationCouplingSpace W L) := p.1.1
  let π n (p : WholeLocationCouplingSpace W L) := p.2 n
  let μ n := matrixLaw (W n) (L n)
  let ν := MarkedPoissonSample.law
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp
    (hTarget.symm ▸ inferInstanceAs (IsProbabilityMeasure MarkedPoissonSample.law))
  let E n := scaledSpectralCountEvent (W := W n) (L := L n) (s n) (z n) B m
  let D := poissonSpectralCountEvent B m
  have hE n : MeasurableSet (E n) := measurableSet_scaledSpectralCountEvent (s n) (z n) hB m
  have hD : MeasurableSet D := measurableSet_poissonSpectralCountEvent hB m
  let E' n := π n ⁻¹' E n
  let D' := τ ⁻¹' D
  have hE' n : MeasurableSet (E' n) := hπ n (hE n)
  have hD' : MeasurableSet D' := hτ hD
  have hMassE n : P.real (E' n) = (μ n).real (E n) := by
    change (P (π n ⁻¹' E n)).toReal = _
    rw [← Measure.map_apply (hπ n) (hE n), hMatrix n]
    rfl
  have hPos : 0 < P.real D' := by
    change 0 < (P (τ ⁻¹' D)).toReal
    rw [← Measure.map_apply hτ hD, hTarget]
    change 0 < MarkedPoissonSample.law.real {x | MarkedPoissonSample.spectralWindowCount B x = m}
    rw [MarkedPoissonSample.real_spectralWindowCountEvent hB hBb m]
    exact poissonMeasure_real_singleton_pos m hArea
  have hDiff : Tendsto (fun n ↦ P.real (E' n ∆ D')) atTop (𝓝 0) := by
    apply tendsto_measureReal_zero_of_ae_eventually_notMem P (fun n ↦ (hE' n).symmDiff hD')
    filter_upwards [hAS] with p hp
    filter_upwards [hp.2 0] with n hn
    have he : p ∈ E' n ↔ p ∈ D' := by
      change (scaledBandWindowCount (s n) (z n) B (p.2 n) = m) ↔
        MarkedPoissonSample.spectralWindowCount B p.1.1 = m
      rw [hn]
    simp [Set.mem_symmDiff, he]
  refine ⟨?_, ?_⟩
  · filter_upwards [hDiff.eventually (gt_mem_nhds hPos)] with n hn
    have hBound := (abs_measureReal_sub_le_measureReal_symmDiff (hE' n).nullMeasurableSet
      hD'.nullMeasurableSet).trans_lt hn
    rw [hMassE n] at hBound
    linarith only [(abs_lt.mp hBound).1]
  let A n := periodicBlockProfileJointObservation (W := W n) (L := L n) (s n) (z n)
  have hA n : Measurable (A n) := measurable_periodicBlockProfileJointObservation (s n) (z n)
  let Z := markedPoissonBlockProfileJointObservation
  have hZ : Measurable Z := measurable_markedPoissonBlockProfileJointObservation
  have hCond := tendsto_conditionedObservationLaw_of_ae_tendsto_and_event_variation P
    (fun n ↦ (hA n).comp (hπ n)) (hZ.comp hτ) hE' hD' hPos (hAS.mono fun _ h ↦ h.1) hDiff
  have hSource n :
      conditionedObservationLaw P ((hA n).comp (hπ n)) (E' n) =
        conditionedObservationLaw (μ n) (hA n) (E n) :=
    conditionedObservationLaw_comp_of_measurePreserving ⟨hπ n, hMatrix n⟩ (hA n) (hE n)
  have hModel : conditionedObservationLaw P (hZ.comp hτ) D' = conditionedObservationLaw ν hZ D :=
    conditionedObservationLaw_comp_of_measurePreserving ⟨hτ, hTarget⟩ hZ hD
  simpa only [hSource, hModel] using hCond

end NHBandPoisson
