module

public import NHBandPoisson.SeparatedRingOpenBothScaleOrderedBorelCountCoupling
public import NHBandPoisson.WeakObservationLawStability

/-! Weak convergence jointly for both ensembles and both unfolding scales. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

abbrev RingOpenBothScaleSeparatedCountGeometry (C : Type*) := (Bool × Bool) → SeparatedOrderedCountGeometry C

def ringOpenBothScaleSeparatedCountGeometry {C : Type*} {W L : ℕ}
    (t : Bool → C → ℝ) (v : C → ℂ) (B : C → ℕ → Set ℂ) (x : BandMatrix W L) : RingOpenBothScaleSeparatedCountGeometry C :=
  fun p ↦ locallyUnfoldedSeparatedOrderedCountGeometry (t p.2) v B (cutPairView x p.1)

theorem measurable_ringOpenBothScaleSeparatedCountGeometry {C : Type*} {W L : ℕ}
    (t : Bool → C → ℝ) (v : C → ℂ) {B : C → ℕ → Set ℂ} (hB : ∀ c j, MeasurableSet (B c j)) :
    Measurable (ringOpenBothScaleSeparatedCountGeometry (W := W) (L := L) t v B) :=
  measurable_pi_iff.mpr fun p ↦
    (measurable_locallyUnfoldedSeparatedOrderedCountGeometry (t p.2) v hB).comp (measurable_cutPairView _ _ p.1)

def ringOpenBothScaleSeparatedPoissonGeometry {C : Type*} (B : C → ℕ → Set ℂ)
    (x : C → PlanarPoissonSample.State) : RingOpenBothScaleSeparatedCountGeometry C :=
  fun _ ↦ separatedPoissonOrderedCountGeometry B x

theorem measurable_ringOpenBothScaleSeparatedPoissonGeometry {C : Type*} {B : C → ℕ → Set ℂ}
    (hB : ∀ c j, MeasurableSet (B c j)) : Measurable (ringOpenBothScaleSeparatedPoissonGeometry B) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_separatedPoissonOrderedCountGeometry hB

set_option maxHeartbeats 8500000 in
theorem tendsto_ringOpenBothScaleSeparatedCountGeometryLaw
    (hCoupling : BulkSeparatedRingOpenBothScaleOrderedBorelCountCoupling.{u})
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    {C : Type u} [Countable C] (a : ℕ → C → ℂ) (R : ℕ → ℝ)
    (hR : ∀ n, 0 ≤ R n) (hA : ∀ n c, ‖a n c‖ ≤ R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) (2 * R n + 1)) atTop (𝓝 0))
    (hSep : ∀ c c', c ≠ c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    {B : C → ℕ → Set ℂ} (hB : ∀ c j, MeasurableSet (B c j)) (hBb : ∀ c j, Bornology.IsBounded (B c j)) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    let v n c := z n + a n c / (s n : ℂ)
    let t n (native : Bool) c := if native then
      Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (v n c)) else s n
    Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n)) (measurable_ringOpenBothScaleSeparatedCountGeometry (t n) (v n) hB))
      atTop (𝓝 (observationLaw (independentPlanarPoissonSampleLaw C) (measurable_ringOpenBothScaleSeparatedPoissonGeometry hB))) := by
  intro s v t
  obtain ⟨P, hTarget, hSource, _, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale C a R hR hA hGrowth hSep z hz B hB hBb
  let A n := BandMatrix (W n) (L n)
  let S := ((C → PlanarPoissonSample.State) × ℝ) × (∀ n, A n)
  let π n (p : S) := p.2 n
  let τ (p : S) := p.1.1
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  have hF n := measurable_ringOpenBothScaleSeparatedCountGeometry (W := W n) (L := L n) (t n) (v n) hB
  have hG := measurable_ringOpenBothScaleSeparatedPoissonGeometry hB
  have h := tendsto_observationLaw_of_ae_tendsto P (fun n ↦ (hF n).comp (hπ n)) (hG.comp hτ)
    (hAS.mono fun _ hp ↦ tendsto_pi_nhds.mpr fun p ↦ hp p.1 p.2)
  have hTarget' : observationLaw P (hG.comp hτ) = observationLaw (independentPlanarPoissonSampleLaw C) hG := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (ringOpenBothScaleSeparatedPoissonGeometry B ∘ τ) =
      (independentPlanarPoissonSampleLaw C).map (ringOpenBothScaleSeparatedPoissonGeometry B)
    rw [← Measure.map_map hG hτ, hTarget]
  rw [hTarget'] at h
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change P.map (ringOpenBothScaleSeparatedCountGeometry (t n) (v n) B ∘ π n) =
    (matrixLaw (W n) (L n)).map (ringOpenBothScaleSeparatedCountGeometry (t n) (v n) B)
  rw [← Measure.map_map (hF n) (hπ n), hSource]

end NHBandPoisson
