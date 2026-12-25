module

public import NHBandPoisson.PeriodicSampledAnchorRankProduct
public import NHBandPoisson.PeriodicNearestArrivalLaw

/-! Mean rectangle counts converge to the Poisson product intensity
on location continuity sets. Finite-grid marks also exhibit the
failure of arbitrary Borel location-set convergence. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal Topology

namespace NHBandPoisson

theorem tendsto_real_uniformRingBlockCoordinateLaw (L : ℕ → ℕ) [∀ n, NeZero (L n)]
    (hL : Tendsto L atTop atTop) {T : Set ℝ} (hFront : uniformBlockLocationLaw (frontier T) = 0) :
    Tendsto (fun n ↦ (uniformRingBlockCoordinateLaw (L n) : Measure ℝ).real T) atTop
      (𝓝 (uniformBlockLocationLaw.real T)) := by
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (tendsto_uniformRingBlockCoordinateLaw L hL) hFront
  exact (ENNReal.continuousAt_toReal (measure_ne_top uniformBlockLocationLaw T)).tendsto.comp h

def BulkPeriodicSampledAnchorRectangleMean : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) → ∀ {B : Set ℂ}, MeasurableSet B → Bornology.IsBounded B →
      ∀ {T : Set ℝ}, MeasurableSet T → uniformBlockLocationLaw (frontier T) = 0 →
        let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
        let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
        Tendsto (fun n ↦ ∫ p, sampledAnchorRectangleCount (s n) (z n) B T p ∂fullOrientedLineAnchorLaw (W n) (L n))
          atTop (𝓝 (volume.real B * uniformBlockLocationLaw.real T))

theorem bulkPeriodicSampledAnchorRectangleMean_of_spectralMean
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit) :
    BulkPeriodicSampledAnchorRectangleMean := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb T hT hFront
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  have hLtop := tendsto_ringBlockCount_atTop_of_poissonScale W L hW hL hN hScale
  simp_rw [integral_sampledAnchorRectangleCount _ _ hB hT]
  exact (tendsto_integral_scaledBandWindowCount_of_mean_limit matrixLaw bulkMeanDensityLimit hMean
    hδ hδ' W L hW hL hN hScale z hz hB hBb).mul (tendsto_real_uniformRingBlockCoordinateLaw L hLtop hFront)

theorem uniformRingBlockCoordinateLaw_rationalRange (L : ℕ) [NeZero L] :
    (uniformRingBlockCoordinateLaw L : Measure ℝ) (range ((↑) : ℚ → ℝ)) = 1 := by
  have : Nonempty (Fin L) := ⟨0⟩
  change ((uniformOn (univ : Set (Fin L))).map (blockCoordinate (L := L))) (range ((↑) : ℚ → ℝ)) = _
  rw [Measure.map_apply Measurable.of_discrete ((countable_range _).measurableSet)]
  rw [show (blockCoordinate (L := L)) ⁻¹' range ((↑) : ℚ → ℝ) = univ by
    ext b
    exact iff_of_true (blockCoordinate_mem_rationalRange b) (mem_univ b)]
  exact measure_univ

theorem integral_sampledAnchorRectangleCount_rationalRange {W L : ℕ} [NeZero L]
    (s : ℝ) (z : ℂ) {B : Set ℂ} (hB : MeasurableSet B) :
    (∫ p, sampledAnchorRectangleCount s z B (range ((↑) : ℚ → ℝ)) p ∂fullOrientedLineAnchorLaw W L) =
      ∫ A, (scaledBandWindowCount s z B A : ℝ) ∂matrixLaw W L := by
  rw [integral_sampledAnchorRectangleCount _ _ hB ((countable_range _).measurableSet), measureReal_def,
    uniformRingBlockCoordinateLaw_rationalRange, ENNReal.toReal_one, mul_one]

theorem MarkedPoissonSample.map_law_nearestMark (r : ℕ) :
    law.map (fun x ↦ (nearestMarkedPoint x r).2) = uniformBlockLocationLaw := by
  have : IsProbabilityMeasure (gammaMeasure ((r : ℝ) + 1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  let F (x : State) := (radialArea (nearestMarkedPoint x r).1, (nearestMarkedPoint x r).2)
  have hF : Measurable F :=
    (continuous_radialArea.measurable.comp measurable_fst).prodMk measurable_snd |>.comp
      (measurable_nearestMarkedPoint r)
  change law.map (Prod.snd ∘ F) = _
  rw [← Measure.map_map measurable_snd hF, show law.map F = _ from map_law_nearestAreaAndLocation r,
    Measure.map_snd_prod, measure_univ, one_smul]

theorem MarkedPoissonSample.ae_nearestMarks_irrational :
    ∀ᵐ x ∂law, ∀ r : ℕ, (nearestMarkedPoint x r).2 ∉ range ((↑) : ℚ → ℝ) := by
  rw [ae_all_iff]
  intro r
  have h : ∀ᵐ u ∂uniformBlockLocationLaw, u ∉ range ((↑) : ℚ → ℝ) :=
    ae_iff.mpr (by simpa only [not_not, Set.setOf_mem_eq] using uniformBlockLocationLaw_rationalRange)
  exact ae_of_ae_map (measurable_snd.comp (measurable_nearestMarkedPoint r)).aemeasurable
    (map_law_nearestMark r |>.symm ▸ h)

end NHBandPoisson
