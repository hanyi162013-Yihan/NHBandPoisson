module

public import NHBandPoisson.SelectedMultiRowEigenlineShareLimit
public import NHBandPoisson.PeriodicOrderedSpectralCountGeometry
public import NHBandPoisson.GeometryPreservingObservationConditioning

/-! Several distinct rows of a common selected block give conditionally
independent Gaussian-square vectors along one Poisson-geometry subsequence.
The subsequence works under every positive window-count event. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def BulkPeriodicCountConditionedMultiRowShareSubsequenceLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 2) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 2) ((W n + 2) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n + 2) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (by omega) (NeZero.pos (L n))).ne'⟩
      let σ n := Real.sqrt (((((W n + 2) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 2) (z n))
      ∀ {k : ℕ} (left : Fin k → Bool) (q : Fin k → ℕ)
        {b : ∀ n, BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n, Measurable (b n)),
        (∀ n U x, b n (unitaryBlockConjugation U x) = b n x) →
        ∀ {r : ℕ}, ∀ e : ∀ n, Fin r ↪ Fin (W n + 2),
        ∀ {m : ℕ} {B : Fin m → Set ℂ}, ∀ hB : (∀ j, MeasurableSet (B j)), (∀ j, Bornology.IsBounded (B j)) →
          let hG n := measurable_periodicOrderedSpectralCountGeometry (W := W n + 2) (L := L n) (σ n) (z n) hB
          let hR n j := measurable_periodicRadialRankLineIndex (W := W n + 2) (L := L n)
            (left j) (σ n) (z n) (rankIndexWithFallback _ (q j))
          let hK n := (continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
            (measurable_conjSelectedNormalizedBlockDirections left (hR n) (hb n))
          let hM n := (hG n).prodMk (measurable_selectedScaledMultiRowEigenlineShares left (hR n) (hb n) (e n))
          ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (OrderedSpectralCountGeometry m × GaussianCovarianceCone (Fin k × Fin 2))),
            StrictMono t ∧
            Q.map Prod.fst = observationLaw MarkedPoissonSample.law (measurable_poissonOrderedSpectralCountGeometry hB) ∧
            (∀ᵐ a ∂(Q : Measure (OrderedSpectralCountGeometry m × GaussianCovarianceCone (Fin k × Fin 2))),
              a.2 ∈ unitComplexProjectionCovarianceBox (Fin k)) ∧
            Tendsto (fun n ↦ observationLaw (matrixLaw (W (t n) + 2) (L (t n))) ((hG (t n)).prodMk (hK (t n))))
              atTop (𝓝 Q) ∧
            Tendsto (fun n ↦ observationLaw (matrixLaw (W (t n) + 2) (L (t n))) (hM (t n)))
              atTop (𝓝 (squaredGaussianProjectionRowsWithGeometryLaw Q)) ∧
            ∀ C : Set (Fin m → ℕ), 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C) →
              let D : Set (OrderedSpectralCountGeometry m × GaussianCovarianceCone (Fin k × Fin 2)) :=
                (Prod.snd ∘ Prod.fst) ⁻¹' C
              Tendsto (fun n ↦ conditionedObservationLaw (matrixLaw (W (t n) + 2) (L (t n))) (hM (t n))
                (scaledSpectralCountVectorEvent (σ (t n)) (z (t n)) B C))
                atTop (𝓝 (squaredGaussianProjectionRowsWithGeometryLaw
                  (conditionedObservationLaw (Q : Measure (OrderedSpectralCountGeometry m ×
                    GaussianCovarianceCone (Fin k × Fin 2))) measurable_id D)))

set_option maxHeartbeats 6200000 in
theorem bulkPeriodicCountConditionedMultiRowShareSubsequenceLaw_of_borelCoupling
    (hCoupling : BulkPeriodicSampledAnchorProfileBorelCoupling) :
    BulkPeriodicCountConditionedMultiRowShareSubsequenceLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz _ _ σ k left q b hb hbInv r e m B hB hBb hG hR hK hM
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
  obtain ⟨t, Q, ht, hQ, hQS, hCov, hWeak⟩ := exists_selectedScaledMultiRowEigenlineShares_subsequence_of_geometry
    W L hW μ hInv hSupport left hR hRInv hG hGInv hb hbInv e hGeom
  refine ⟨t, Q, ht, hQ, hQS, hCov, hWeak, ?_⟩
  intro C hPos D
  let Y := OrderedSpectralCountGeometry m × GaussianCovarianceCone (Fin k × Fin 2)
  let E : Set (OrderedSpectralCountGeometry m) := Prod.snd ⁻¹' C
  have hE : IsClopen E := (isClopen_discrete C).preimage continuous_snd
  have hP : 0 < (Q : Measure Y).real (Prod.fst ⁻¹' E) := by
    rw [← map_measureReal_apply (μ := (Q : Measure Y)) measurable_fst hE.1.measurableSet]
    change 0 < ((Q.map Prod.fst : ProbabilityMeasure (OrderedSpectralCountGeometry m)) : Measure
      (OrderedSpectralCountGeometry m)).real E
    rw [hQ]
    change 0 < (MarkedPoissonSample.law.map (poissonOrderedSpectralCountGeometry B)).real E
    rwa [map_measureReal_apply (measurable_poissonOrderedSpectralCountGeometry hB) hE.1.measurableSet]
  let μ' n := matrixLaw (W (t n) + 2) (L (t n))
  let κ := Measure.pi (fun _ : Fin r ↦ stdGaussian (EuclideanSpace ℝ (Fin k × Fin 2)))
  let F := squaredGaussianProjectionRowsReadout (I := Fin k) (R := Fin r) (X := OrderedSpectralCountGeometry m)
  have hF : Measurable F := continuous_squaredGaussianProjectionRowsReadout.measurable
  exact tendsto_conditionedObservationLaw_of_geometry κ hF rfl μ' (fun n ↦ hG (t n))
    (fun n ↦ measurable_selectedScaledMultiRowEigenlineShares left (hR (t n)) (hb (t n)) (e (t n))) hWeak hE hP

end NHBandPoisson
