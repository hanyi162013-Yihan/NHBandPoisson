module

public import NHBandPoisson.ClusteredRankCoincidenceLabels
public import NHBandPoisson.PoissonNearestAtomCoincidenceBounds

/-! The probability of choosing the same nearest eigenvalue at two
moving centers converges to the shared-nearest-atom probability. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

set_option maxHeartbeats 14500000 in
theorem tendsto_movingClusteredNearestCoincidenceProbability
    (hCoupling : BulkMovingClusteredRingOpenRankCoincidenceCoupling.{u})
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    {C : Type u} [Countable C] (a : ℕ → C → ℂ) (R : ℕ → ℝ)
    (hR : ∀ n, 0 ≤ R n) (hA : ∀ n c, ‖a n c‖ ≤ R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) (2 * R n + 1)) atTop (𝓝 0))
    (hSep : ∀ c c', c ≠ c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    {J : Type u} [Countable J] (d : C → J → ℂ) (e : ℕ → C → J → ℂ)
    (he : ∀ c j, Tendsto (fun n ↦ e n c j) atTop (𝓝 (d c j)))
    (view : Bool) (c : C) (j j' : J) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    let v n c := z n + a n c / (s n : ℂ)
    let w n (j : C × J) := v n j.1 + e n j.1 j.2 / (s n : ℂ)
    Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real {A |
      ringOpenClusteredAnchorRank (s n) (w n) (e n) A view c (j, 0) =
        ringOpenClusteredAnchorRank (s n) (w n) (e n) A view c (j', 0)}) atTop
      (𝓝 (PlanarPoissonSample.law.real {p |
        PlanarPoissonSample.nearestAtomAt (d c j) p = PlanarPoissonSample.nearestAtomAt (d c j') p})) := by
  intro s v w
  let pairs : Fin 1 → ClusteredRankPair C J := fun _ ↦ ⟨view, c, (j, 0), (j', 0)⟩
  let E : Set (Fin 1 → Bool) := {b | b 0 = true}
  let ν := independentPlanarPoissonSampleLaw C
  let U n (A : BandMatrix (W n) (L n)) :=
    clusteredRankCoincidenceLabels pairs (ringOpenClusteredAnchorRank (s n) (w n) (e n) A)
  let V (p : C → PlanarPoissonSample.State) := clusteredRankCoincidenceLabels pairs (clusteredPoissonAnchorRank d p)
  have h := (tendsto_movingClusteredRankCoincidenceLabels hCoupling hδ hδ' W L hW hL hN hScale
    a R hR hA hGrowth hSep z hz d e he (B := fun _ _ ↦ ∅) (fun _ _ ↦ MeasurableSet.empty)
    (fun _ _ ↦ Bornology.isBounded_empty) pairs).1.tendsto_at E
  change Tendsto (fun n ↦ ((matrixLaw (W n) (L n)).map (U n)).real E) atTop (𝓝 ((ν.map V).real E)) at h
  let S := {p : PlanarPoissonSample.State |
    PlanarPoissonSample.nearestAtomAt (d c j) p = PlanarPoissonSample.nearestAtomAt (d c j') p}
  have hS : MeasurableSet S := measurableSet_eq_fun (PlanarPoissonSample.measurable_nearestAtomAt (d c j))
    (PlanarPoissonSample.measurable_nearestAtomAt (d c j'))
  have hTarget : (ν.map V).real E = PlanarPoissonSample.law.real S := by
    rw [map_measureReal_apply (measurable_clusteredPoissonRankCoincidenceLabels d pairs) MeasurableSet.of_discrete]
    have hSet : V ⁻¹' E = (fun x : C → PlanarPoissonSample.State ↦ x c) ⁻¹' S := by
      ext x
      simp [V, E, pairs, S, clusteredRankCoincidenceLabels, clusteredPoissonAnchorRank,
        PlanarPoissonSample.nearestAtomAt]
      by_cases heq : PlanarPoissonSample.translatedRadialSpectralPoint (d c j) (x c) 0 + d c j =
          PlanarPoissonSample.translatedRadialSpectralPoint (d c j') (x c) 0 + d c j'
      <;> simp [heq]
    rw [hSet, ← map_measureReal_apply (measurable_pi_apply c) hS, map_independentPlanarPoissonSampleLaw_eval]
  rw [hTarget] at h
  refine h.congr fun n ↦ ?_
  rw [map_measureReal_apply (measurable_ringOpenClusteredRankCoincidenceLabels (s n) (w n) (e n) pairs)
    MeasurableSet.of_discrete]
  congr 1
  ext A
  simp [E, pairs, clusteredRankCoincidenceLabels]

end NHBandPoisson
