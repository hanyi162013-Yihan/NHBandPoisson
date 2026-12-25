module

public import NHBandPoisson.MovingClusteredPoissonGeometry
public import NHBandPoisson.WeakObservationAlmostSureCoupling

/-! Moving clustered centers have a full-sequence coupling with their
translated Poisson limits, preserving the actual wraparound deletion. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

def BulkMovingClusteredRingOpenVagueBorelCountCoupling : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ W L : ℕ → ℕ, (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
      Tendsto (fun n ↦ W n * L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
      ∀ (C : Type u) [Countable C], ∀ (a : ℕ → C → ℂ) (R : ℕ → ℝ),
        (∀ n, 0 ≤ R n) → (∀ n c, ‖a n c‖ ≤ R n) →
        Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) (2 * R n + 1)) atTop (𝓝 0) →
        (∀ c c', c ≠ c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop) →
        ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
          ∀ (J : Type u) [Countable J] (d : C → J → ℂ) (e : ℕ → C → J → ℂ),
            (∀ c j, Tendsto (fun n ↦ e n c j) atTop (𝓝 (d c j))) →
            ∀ (B : C × J → ℕ → Set ℂ) (hB : ∀ j m, MeasurableSet (B j m)),
              (∀ j m, Bornology.IsBounded (B j m)) →
            let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
            let v n c := z n + a n c / (s n : ℂ)
            let w n (j : C × J) := v n j.1 + e n j.1 j.2 / (s n : ℂ)
            let t n (native : Bool) (j : C × J) := if native then
              Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (w n j)) else s n
            ∃ P : Measure (((C → PlanarPoissonSample.State) × ℝ) × (∀ n, BandMatrix (W n) (L n))),
              P.map (fun p ↦ p.1.1) = independentPlanarPoissonSampleLaw C ∧
              (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
              (∀ n, P.map (fun p ↦ (p.2 n, cutPeriodicWrap (p.2 n))) =
                (matrixLaw (W n) (L n)).map (fun A ↦ (A, cutPeriodicWrap A))) ∧
              ∀ᵐ p ∂P, ∀ view native : Bool,
                Tendsto (fun n ↦ jointScaledBandConfiguration (t n native) (w n) (cutPairView (p.2 n) view))
                  atTop (𝓝 (fun j ↦ PlanarVagueMeasure.translate (d j.1 j.2)
                    (PlanarPoissonSample.configuration (p.1.1 j.1)))) ∧
                ∀ (j : C × J) (m : ℕ), ∀ᶠ n in atTop,
                  scaledBandWindowCount (t n native j) (w n j) (B j m) (cutPairView (p.2 n) view) =
                    PlanarPoissonSample.borelWindowCount (translatedWindow (d j.1 j.2) (B j m)) (p.1.1 j.1)

set_option maxHeartbeats 12000000 in
theorem bulkMovingClusteredRingOpenVagueBorelCountCoupling_of_law
    (hLaw : BulkMovingClusteredRingOpenSpectralGeometryLaw.{u}) :
    BulkMovingClusteredRingOpenVagueBorelCountCoupling.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale C _ a R hR hA hGrowth hSep z hz J _ d e he B hB hBb s v w t
  have h := hLaw δ hδ hδ' W L hW hL hN hScale C a R hR hA hGrowth hSep z hz J d e he B hB hBb
  obtain ⟨P, hTarget, hSource, hAS⟩ := exists_fullSequenceObservationCoupling_of_pseudometrizable
    (fun n ↦ matrixLaw (W n) (L n)) (independentPlanarPoissonSampleLaw C)
    (fun n ↦ ringOpenClusteredSpectralGeometry (t n) (w n) B)
    (fun n ↦ measurable_ringOpenClusteredSpectralGeometry (t n) (w n) hB)
    (ringOpenClusteredPoissonSpectralGeometry d B) (measurable_ringOpenClusteredPoissonSpectralGeometry d hB) h
  refine ⟨P, hTarget, hSource, ?_, ?_⟩
  · intro n
    have hF : Measurable (fun A : BandMatrix (W n) (L n) ↦ (A, cutPeriodicWrap A)) :=
      measurable_id.prodMk (continuous_cutPeriodicWrap (W n) (L n)).measurable
    rw [← hSource n, Measure.map_map hF ((measurable_pi_apply n).comp measurable_snd)]
    rfl
  filter_upwards [hAS] with p hp view native
  refine ⟨tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mp hp.fst_nhds ((view, native), j), ?_⟩
  intro j m
  have hj := tendsto_pi_nhds.mp hp.snd_nhds (((view, native), j), m)
  rw [nhds_discrete ℕ, tendsto_pure] at hj
  exact hj

end NHBandPoisson
