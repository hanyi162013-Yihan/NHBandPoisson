module

public import NHBandPoisson.PeriodicPairedEigenlineShareLimit
public import NHBandPoisson.PeriodicOrderedSpectralCountGeometry
public import NHBandPoisson.PairedShareGeometryConditioning

/-! A single paired-share subsequence also works under every positive
event of the observed bounded Borel window counts. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def BulkPeriodicCountConditionedPairedShareSubsequenceLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 2) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 2) ((W n + 2) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n + 2) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (by omega) (NeZero.pos (L n))).ne'⟩
      let σ n := Real.sqrt (((((W n + 2) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 2) (z n))
      ∀ (left left' : Bool) (q q' : ℕ)
        {b : ∀ n, BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n, Measurable (b n)),
        (∀ n U x, b n (unitaryBlockConjugation U x) = b n x) → ∀ i : ∀ n, Fin (W n + 2),
        ∀ {m : ℕ} {B : Fin m → Set ℂ}, ∀ hB : (∀ j, MeasurableSet (B j)), (∀ j, Bornology.IsBounded (B j)) →
          let hG n := measurable_periodicOrderedSpectralCountGeometry (W := W n + 2) (L := L n) (σ n) (z n) hB
          let hR n := measurable_periodicRadialRankLineIndex (W := W n + 2) (L := L n)
            left (σ n) (z n) (rankIndexWithFallback _ q)
          let hR' n := measurable_periodicRadialRankLineIndex (W := W n + 2) (L := L n)
            left' (σ n) (z n) (rankIndexWithFallback _ q')
          let hM n := (hG n).prodMk
            (measurable_selectedScaledPairedCoordinateShare left left' (hR n) (hR' n) (hb n) (i n))
          ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (OrderedSpectralCountGeometry m × ℝ)), StrictMono t ∧
            Q.map Prod.fst = observationLaw MarkedPoissonSample.law (measurable_poissonOrderedSpectralCountGeometry hB) ∧
            (∀ᵐ a ∂(Q : Measure (OrderedSpectralCountGeometry m × ℝ)), a.2 ∈ Icc (0 : ℝ) 1) ∧
            Tendsto (fun n ↦ observationLaw (matrixLaw (W (t n) + 2) (L (t n)))
              ((hG (t n)).prodMk (measurable_selectedPairedBlockOverlap left left' (hR (t n)) (hR' (t n)) (hb (t n)))))
              atTop (𝓝 Q) ∧
            Tendsto (fun n ↦ observationLaw (matrixLaw (W (t n) + 2) (L (t n))) (hM (t n)))
              atTop (𝓝 (gaussianPairedShareWithGeometryLaw Q)) ∧
            ∀ C : Set (Fin m → ℕ), 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C) →
              let D : Set (OrderedSpectralCountGeometry m × ℝ) :=
                (Prod.snd ∘ Prod.fst) ⁻¹' C
              Tendsto (fun n ↦ conditionedObservationLaw (matrixLaw (W (t n) + 2) (L (t n))) (hM (t n))
                (scaledSpectralCountVectorEvent (σ (t n)) (z (t n)) B C))
                atTop (𝓝 (gaussianPairedShareWithGeometryLaw
                  (conditionedObservationLaw (Q : Measure (OrderedSpectralCountGeometry m × ℝ)) measurable_id D)))

set_option maxHeartbeats 4200000 in
theorem bulkPeriodicCountConditionedPairedShareSubsequenceLaw_of_borelCoupling
    (hCoupling : BulkPeriodicSampledAnchorProfileBorelCoupling) : BulkPeriodicCountConditionedPairedShareSubsequenceLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz _ _ σ left left' q q' b hb hbInv i m B hB hBb hG hR hR' hM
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
  have hRInv n (U : BlockUnitaryFamily (W n + 2) (L n)) (A : BandMatrix (W n + 2) (L n)) :=
    periodicRadialRankLineIndex_unitaryBlockConjugation left (σ n) (z n)
      (rankIndexWithFallback (Fintype.card (Site (W n + 2) (L n))) q) U A
  have hR'Inv n (U : BlockUnitaryFamily (W n + 2) (L n)) (A : BandMatrix (W n + 2) (L n)) :=
    periodicRadialRankLineIndex_unitaryBlockConjugation left' (σ n) (z n)
      (rankIndexWithFallback (Fintype.card (Site (W n + 2) (L n))) q') U A
  obtain ⟨t, Q, ht, hQ, hQS, hO, hWeak⟩ :=
    exists_selectedScaledPairedCoordinateShare_subsequence_of_geometry W L hW μ hInv hSupport
      left left' hR hR' hRInv hR'Inv hG hGInv hb hbInv i hGeom
  refine ⟨t, Q, ht, hQ, hQS, hO, hWeak, ?_⟩
  intro C hPos D
  let E : Set (OrderedSpectralCountGeometry m) := Prod.snd ⁻¹' C
  have hE : IsClopen E := (isClopen_discrete C).preimage continuous_snd
  have hP : 0 < (Q : Measure (OrderedSpectralCountGeometry m × ℝ)).real (Prod.fst ⁻¹' E) := by
    rw [← map_measureReal_apply (μ := (Q : Measure (OrderedSpectralCountGeometry m × ℝ))) measurable_fst hE.1.measurableSet]
    change 0 < ((Q.map Prod.fst : ProbabilityMeasure (OrderedSpectralCountGeometry m)) : Measure
      (OrderedSpectralCountGeometry m)).real E
    rw [hQ]
    change 0 < (MarkedPoissonSample.law.map (poissonOrderedSpectralCountGeometry B)).real E
    rwa [map_measureReal_apply (measurable_poissonOrderedSpectralCountGeometry hB) hE.1.measurableSet]
  let μ' n := matrixLaw (W (t n) + 2) (L (t n))
  exact tendsto_conditionedPairedShareObservationLaw_of_geometry μ' (fun n ↦ hG (t n))
    (fun n ↦ measurable_selectedScaledPairedCoordinateShare left left' (hR (t n)) (hR' (t n)) (hb (t n)) (i (t n)))
      hWeak hE hP

end NHBandPoisson
