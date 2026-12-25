module

public import NHBandPoisson.MovingClusteredRankCoincidenceCoupling

/-! The joint clustered spectral observation includes vague configurations,
Borel counts, and the entire radial sequence at every center. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

abbrev RingOpenClusteredRankedSpectralGeometry (C J : Type*) :=
  RingOpenClusteredSpectralGeometry C J × (ClusteredSpectralView C J → ℕ → ℂ)

def ringOpenClusteredRankedSpectralGeometry {C J : Type*} {W L : ℕ}
    (t : Bool → C × J → ℝ) (w : C × J → ℂ) (B : C × J → ℕ → Set ℂ) (A : BandMatrix W L) :
    RingOpenClusteredRankedSpectralGeometry C J :=
  (ringOpenClusteredSpectralGeometry t w B A,
    fun j ↦ rankedUnfoldedBandSpectrum (t j.1.2 j.2) (w j.2) (cutPairView A j.1.1))

theorem measurable_ringOpenClusteredRankedSpectralGeometry {C J : Type*} {W L : ℕ}
    (t : Bool → C × J → ℝ) (w : C × J → ℂ) {B : C × J → ℕ → Set ℂ}
    (hB : ∀ j m, MeasurableSet (B j m)) :
    Measurable (ringOpenClusteredRankedSpectralGeometry (W := W) (L := L) t w B) := by
  apply (measurable_ringOpenClusteredSpectralGeometry t w hB).prodMk
  apply measurable_pi_iff.mpr
  intro j
  exact (measurable_rankedUnfoldedBandSpectrum (t j.1.2 j.2) (w j.2)).comp (measurable_cutPairView W L j.1.1)

def ringOpenClusteredPoissonRankedSpectralGeometry {C J : Type*} (d : C → J → ℂ) (B : C × J → ℕ → Set ℂ)
    (x : C → PlanarPoissonSample.State) : RingOpenClusteredRankedSpectralGeometry C J :=
  (ringOpenClusteredPoissonSpectralGeometry d B x,
    fun j ↦ PlanarPoissonSample.translatedRadialSpectralPoint (d j.2.1 j.2.2) (x j.2.1))

theorem measurable_ringOpenClusteredPoissonRankedSpectralGeometry {C J : Type*} (d : C → J → ℂ)
    {B : C × J → ℕ → Set ℂ} (hB : ∀ j m, MeasurableSet (B j m)) :
    Measurable (ringOpenClusteredPoissonRankedSpectralGeometry d B) := by
  apply (measurable_ringOpenClusteredPoissonSpectralGeometry d hB).prodMk
  apply measurable_pi_iff.mpr
  intro j
  apply measurable_pi_iff.mpr
  intro q
  exact (PlanarPoissonSample.measurable_translatedRadialSpectralPoint (d j.2.1 j.2.2) q).comp
    (measurable_pi_apply j.2.1)

theorem tendsto_ringOpenClusteredRankedSpectralGeometry
    {C J : Type*} {W L : ℕ → ℕ} (A : ∀ n, BandMatrix (W n) (L n))
    (t : ℕ → Bool → C × J → ℝ) (w : ℕ → C × J → ℂ) (B : C × J → ℕ → Set ℂ)
    (d : C → J → ℂ) (p : C → PlanarPoissonSample.State)
    (h : ∀ view native : Bool,
      Tendsto (fun n ↦ jointScaledBandConfiguration (t n native) (w n) (cutPairView (A n) view))
        atTop (𝓝 (fun j ↦ PlanarVagueMeasure.translate (d j.1 j.2) (PlanarPoissonSample.configuration (p j.1)))) ∧
      Tendsto (fun n j ↦ rankedUnfoldedBandSpectrum (t n native j) (w n j) (cutPairView (A n) view))
        atTop (𝓝 (fun j ↦ PlanarPoissonSample.translatedRadialSpectralPoint (d j.1 j.2) (p j.1))) ∧
      ∀ (j : C × J) (m : ℕ), ∀ᶠ n in atTop,
        scaledBandWindowCount (t n native j) (w n j) (B j m) (cutPairView (A n) view) =
          PlanarPoissonSample.borelWindowCount (translatedWindow (d j.1 j.2) (B j m)) (p j.1)) :
    Tendsto (fun n ↦ ringOpenClusteredRankedSpectralGeometry (t n) (w n) B (A n)) atTop
      (𝓝 (ringOpenClusteredPoissonRankedSpectralGeometry d B p)) := by
  apply Tendsto.prodMk_nhds
  · apply Tendsto.prodMk_nhds
    · exact tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mp (h j.1.1 j.1.2).1 j.2
    · apply tendsto_pi_nhds.mpr
      intro j
      rw [nhds_discrete ℕ, tendsto_pure]
      exact (h j.1.1.1 j.1.1.2).2.2 j.1.2 j.2
  · exact tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mp (h j.1.1 j.1.2).2.1 j.2

end NHBandPoisson
