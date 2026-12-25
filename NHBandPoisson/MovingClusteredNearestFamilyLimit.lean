module

public import NHBandPoisson.MovingClusteredNearestCoincidenceLimit
public import NHBandPoisson.PoissonSharedNearestFamilyDensity

/-! The nearest eigenvalues selected at a finite family of moving
centers have an exact limiting shared-atom probability. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

theorem clusteredRankCoincidenceLabels_eq_true_iff {C J I : Type*} (pairs : I → ClusteredRankPair C J)
    (x : Bool → C → J × ℕ → ℂ) (i : I) :
    clusteredRankCoincidenceLabels pairs x i = true ↔
      x (pairs i).view (pairs i).cluster (pairs i).first = x (pairs i).view (pairs i).cluster (pairs i).second := by
  classical
  by_cases h : x (pairs i).view (pairs i).cluster (pairs i).first = x (pairs i).view (pairs i).cluster (pairs i).second
  <;> simp [clusteredRankCoincidenceLabels, h]

set_option maxHeartbeats 16000000 in
theorem tendsto_movingClusteredNearestFamilyCoincidenceProbability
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
    (view : Bool) (c : C) {m : ℕ} (j : Fin m → J) (i₀ : Fin m) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    let v n c := z n + a n c / (s n : ℂ)
    let w n (j : C × J) := v n j.1 + e n j.1 j.2 / (s n : ℂ)
    Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real {A |
      ∀ i, ringOpenClusteredAnchorRank (s n) (w n) (e n) A view c (j i, 0) =
        ringOpenClusteredAnchorRank (s n) (w n) (e n) A view c (j i₀, 0)}) atTop
      (𝓝 (∫ u, PlanarPoissonSample.sharedNearestFamilyDensity (fun i ↦ d c (j i)) u)) := by
  intro s v w
  let pairs : Fin m → ClusteredRankPair C J := fun i ↦ ⟨view, c, (j i, 0), (j i₀, 0)⟩
  let E : Set (Fin m → Bool) := {b | ∀ i, b i = true}
  let ν := independentPlanarPoissonSampleLaw C
  let U n (A : BandMatrix (W n) (L n)) :=
    clusteredRankCoincidenceLabels pairs (ringOpenClusteredAnchorRank (s n) (w n) (e n) A)
  let V (x : C → PlanarPoissonSample.State) := clusteredRankCoincidenceLabels pairs (clusteredPoissonAnchorRank d x)
  have h := (tendsto_movingClusteredRankCoincidenceLabels hCoupling hδ hδ' W L hW hL hN hScale
    a R hR hA hGrowth hSep z hz d e he (B := fun _ _ ↦ ∅) (fun _ _ ↦ MeasurableSet.empty)
    (fun _ _ ↦ Bornology.isBounded_empty) pairs).1.tendsto_at E
  change Tendsto (fun n ↦ ((matrixLaw (W n) (L n)).map (U n)).real E) atTop (𝓝 ((ν.map V).real E)) at h
  let k (i : Fin m) := d c (j i)
  let S := PlanarPoissonSample.sharedNearestFamilyEvent k i₀
  have hS : MeasurableSet S := PlanarPoissonSample.measurableSet_sharedNearestFamilyEvent k i₀
  have hTarget : (ν.map V).real E = ∫ u, PlanarPoissonSample.sharedNearestFamilyDensity k u := by
    rw [map_measureReal_apply (measurable_clusteredPoissonRankCoincidenceLabels d pairs) MeasurableSet.of_discrete]
    have hSet : V ⁻¹' E = (fun x : C → PlanarPoissonSample.State ↦ x c) ⁻¹' S := by
      ext x
      change (∀ i, clusteredRankCoincidenceLabels pairs (clusteredPoissonAnchorRank d x) i = true) ↔ _
      simp only [clusteredRankCoincidenceLabels_eq_true_iff]
      rfl
    rw [hSet, ← map_measureReal_apply (measurable_pi_apply c) hS, map_independentPlanarPoissonSampleLaw_eval]
    exact PlanarPoissonSample.real_sharedNearestFamilyEvent_eq_integral k i₀ (finite_range k).isBounded
  rw [hTarget] at h
  refine h.congr fun n ↦ ?_
  rw [map_measureReal_apply (measurable_ringOpenClusteredRankCoincidenceLabels (s n) (w n) (e n) pairs)
    MeasurableSet.of_discrete]
  congr 1
  ext A
  change (∀ i, clusteredRankCoincidenceLabels pairs (ringOpenClusteredAnchorRank (s n) (w n) (e n) A) i = true) ↔ _
  simp only [clusteredRankCoincidenceLabels_eq_true_iff]
  rfl

end NHBandPoisson
