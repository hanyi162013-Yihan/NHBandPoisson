module

public import NHBandPoisson.PeriodicPairedEigenlineShareFamilyLimit
public import NHBandPoisson.GeometryPreservingObservationConditioning

/-! Vanishing collision probabilities suffice for the finite family limit.
The same subsequence works under every positive spectral-count event. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def BulkPeriodicCountConditionedPairedShareFamilySubsequenceLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 2) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 2) ((W n + 2) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n + 2) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (by omega) (NeZero.pos (L n))).ne'⟩
      let σ n := Real.sqrt (((((W n + 2) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 2) (z n))
      ∀ {k : ℕ} (left left' : Fin k → Bool) (q q' : Fin k → ℕ)
        {b : ∀ n, Fin k → BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n j, Measurable (b n j)),
        (∀ n j U x, b n j (unitaryBlockConjugation U x) = b n j x) →
        Tendsto (fun n ↦ (matrixLaw (W n + 2) (L n)).real (selectedBlockCollisionEvent (b n))) atTop (𝓝 0) →
        ∀ i : ∀ n, Fin k → Fin (W n + 2),
        ∀ {m : ℕ} {B : Fin m → Set ℂ}, ∀ hB : (∀ j, MeasurableSet (B j)), (∀ j, Bornology.IsBounded (B j)) →
          let hG n := measurable_periodicOrderedSpectralCountGeometry (W := W n + 2) (L := L n) (σ n) (z n) hB
          let hR n j := measurable_periodicRadialRankLineIndex (W := W n + 2) (L := L n)
            (left j) (σ n) (z n) (rankIndexWithFallback _ (q j))
          let hR' n j := measurable_periodicRadialRankLineIndex (W := W n + 2) (L := L n)
            (left' j) (σ n) (z n) (rankIndexWithFallback _ (q' j))
          let hO n := (hG n).prodMk (Measurable.of_eval fun j ↦
            measurable_selectedPairedBlockOverlap (left j) (left' j) (hR n j) (hR' n j) (hb n j))
          let hM n := (hG n).prodMk (Measurable.of_eval fun j ↦
            measurable_selectedScaledPairedCoordinateShare (left j) (left' j) (hR n j) (hR' n j) (hb n j) (i n j))
          ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (OrderedSpectralCountGeometry m × (Fin k → ℝ))), StrictMono t ∧
            Q.map Prod.fst = observationLaw MarkedPoissonSample.law (measurable_poissonOrderedSpectralCountGeometry hB) ∧
            (∀ᵐ a ∂(Q : Measure (OrderedSpectralCountGeometry m × (Fin k → ℝ))), ∀ j, a.2 j ∈ Icc (0 : ℝ) 1) ∧
            Tendsto (fun n ↦ observationLaw (matrixLaw (W (t n) + 2) (L (t n))) (hO (t n))) atTop (𝓝 Q) ∧
            Tendsto (fun n ↦ observationLaw (matrixLaw (W (t n) + 2) (L (t n))) (hM (t n)))
              atTop (𝓝 (gaussianPairedShareFamilyWithGeometryLaw Q)) ∧
            ∀ C : Set (Fin m → ℕ), 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C) →
              let D : Set (OrderedSpectralCountGeometry m × (Fin k → ℝ)) :=
                (Prod.snd ∘ Prod.fst) ⁻¹' C
              Tendsto (fun n ↦ conditionedObservationLaw (matrixLaw (W (t n) + 2) (L (t n))) (hM (t n))
                (scaledSpectralCountVectorEvent (σ (t n)) (z (t n)) B C))
                atTop (𝓝 (gaussianPairedShareFamilyWithGeometryLaw
                  (conditionedObservationLaw (Q : Measure (OrderedSpectralCountGeometry m × (Fin k → ℝ))) measurable_id D)))

set_option maxHeartbeats 5000000 in
theorem bulkPeriodicCountConditionedPairedShareFamilySubsequenceLaw_of_borelCoupling
    (hCoupling : BulkPeriodicSampledAnchorProfileBorelCoupling) : BulkPeriodicCountConditionedPairedShareFamilySubsequenceLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz _ _ σ k left left' q q' b hb hbInv hBad i m B hB hBb hG hR hR' hO hM
  let := upgradeIsCompletelyMetrizable (OrderedSpectralCountGeometry m)
  let μ n := matrixLaw (W n + 2) (L n)
  have hInv n (U : BlockUnitaryFamily (W n + 2) (L n)) : (μ n).map (unitaryBlockConjugation U) = μ n :=
    (measurePreserving_unitaryBlockConjugation U).map_eq
  have hSupport n : ∀ᵐ A ∂μ n, HasPositiveOrientedBlockRepresentatives A :=
    ae_gaussianBlockBandLaw_hasPositiveOrientedBlockRepresentatives false (by omega : 0 < W n + 2) (hL n)
  have hGeom := tendsto_periodicOrderedSpectralCountGeometryLaw hCoupling hδ hδ' (fun n ↦ W n + 2) L
    (fun n ↦ by omega) hL hN hScale z hz hB hBb
  have hGInv n (U : BlockUnitaryFamily (W n + 2) (L n)) (A : BandMatrix (W n + 2) (L n)) :=
    periodicOrderedSpectralCountGeometry_unitary (σ n) (z n) B U A
  have hRInv n j (U : BlockUnitaryFamily (W n + 2) (L n)) (A : BandMatrix (W n + 2) (L n)) :=
    periodicRadialRankLineIndex_unitaryBlockConjugation (left j) (σ n) (z n)
      (rankIndexWithFallback (Fintype.card (Site (W n + 2) (L n))) (q j)) U A
  have hR'Inv n j (U : BlockUnitaryFamily (W n + 2) (L n)) (A : BandMatrix (W n + 2) (L n)) :=
    periodicRadialRankLineIndex_unitaryBlockConjugation (left' j) (σ n) (z n)
      (rankIndexWithFallback (Fintype.card (Site (W n + 2) (L n))) (q' j)) U A
  obtain ⟨t, Q, ht, hQ, hQS, hOverlap, hWeak⟩ :=
    exists_selectedScaledPairedCoordinateShareFamily_subsequence_of_geometry_of_vanishing_collisions
      W L hW μ hInv hSupport left left' hR hR' hRInv hR'Inv hG hGInv hb hbInv hBad i hGeom
  refine ⟨t, Q, ht, hQ, hQS, hOverlap, hWeak, ?_⟩
  intro C hPos D
  let E : Set (OrderedSpectralCountGeometry m) := Prod.snd ⁻¹' C
  have hE : IsClopen E := (isClopen_discrete C).preimage continuous_snd
  have hP : 0 < (Q : Measure (OrderedSpectralCountGeometry m × (Fin k → ℝ))).real (Prod.fst ⁻¹' E) := by
    rw [← map_measureReal_apply (μ := (Q : Measure (OrderedSpectralCountGeometry m × (Fin k → ℝ))))
      measurable_fst hE.1.measurableSet]
    change 0 < ((Q.map Prod.fst : ProbabilityMeasure (OrderedSpectralCountGeometry m)) : Measure
      (OrderedSpectralCountGeometry m)).real E
    rw [hQ]
    change 0 < (MarkedPoissonSample.law.map (poissonOrderedSpectralCountGeometry B)).real E
    rwa [map_measureReal_apply (measurable_poissonOrderedSpectralCountGeometry hB) hE.1.measurableSet]
  let μ' n := matrixLaw (W (t n) + 2) (L (t n))
  let κ := Measure.pi (fun _ : Fin k ↦ circularGaussianPair (1 / 2))
  let F := gaussianPairedFamilyWithGeometry (I := Fin k) (X := OrderedSpectralCountGeometry m)
  have hF : Measurable F := continuous_gaussianPairedFamilyWithGeometry.measurable
  exact tendsto_conditionedObservationLaw_of_geometry κ hF rfl μ' (fun n ↦ hG (t n))
    (fun n ↦ Measurable.of_eval fun j ↦ measurable_selectedScaledPairedCoordinateShare
      (left j) (left' j) (hR (t n) j) (hR' (t n) j) (hb (t n) j) (i (t n) j)) hWeak hE hP

end NHBandPoisson
