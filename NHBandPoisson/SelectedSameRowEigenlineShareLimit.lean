module

public import NHBandPoisson.ComplexProjectionCovarianceCompactness
public import NHBandPoisson.SelectedSameRowEigenlineShares

/-! Arbitrarily many fixed eigenlines in one selected block have joint
Gaussian-square limits from their full complex block Gram data. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 4600000 in
theorem tendsto_selectedScaledSameRowEigenlineShares_with_geometry
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetrizableSpace X] [SecondCountableTopology X]
    (W L : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (μ : ∀ n, Measure (BandMatrix (W n + 2) (L n))) [∀ n, IsProbabilityMeasure (μ n)]
    (hInv : ∀ n (U : BlockUnitaryFamily (W n + 2) (L n)), (μ n).map (unitaryBlockConjugation U) = μ n)
    (hSupport : ∀ n, ∀ᵐ x ∂μ n, HasPositiveOrientedBlockRepresentatives x)
    (left : I → Bool) {s : ∀ n, I → BandMatrix (W n + 2) (L n) → Fin (Fintype.card (Site (W n + 2) (L n)))}
    (hs : ∀ n j, Measurable (s n j))
    (hsInv : ∀ n j U x, s n j (unitaryBlockConjugation U x) = s n j x)
    {g : ∀ n, BandMatrix (W n + 2) (L n) → X} (hg : ∀ n, Measurable (g n))
    (hgInv : ∀ n U x, g n (unitaryBlockConjugation U x) = g n x)
    {b : ∀ n, BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n, Measurable (b n))
    (hbInv : ∀ n U x, b n (unitaryBlockConjugation U x) = b n x)
    (i : ∀ n, Fin (W n + 2)) {Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))}
    (hCov : Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk
      ((continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
        (measurable_selectedNormalizedBlockDirections left (hs n) (hb n))))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk
      (measurable_selectedScaledSameRowEigenlineShares left (hs n) (hb n) (i n))))
      atTop (𝓝 (squaredComplexGaussianMarkedLaw Q)) := by
  have h := tendsto_normalizedProjectionFamily_with_geometry W hW μ hg
    (fun n ↦ measurable_selectedNormalizedBlockDirections left (hs n) (hb n)) hCov
  exact h.congr fun n ↦ (observationLaw_selectedScaledSameRowEigenlineShares_eq_gaussian (μ n) (hInv n)
    (hSupport n) left (hs n) (hsInv n) (hg n) (hgInv n) (hb n) (hbInv n) (i n)).symm

set_option maxHeartbeats 4900000 in
theorem exists_selectedScaledSameRowEigenlineShares_subsequence_of_geometry
    {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (W L : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (μ : ∀ n, Measure (BandMatrix (W n + 2) (L n))) [∀ n, IsProbabilityMeasure (μ n)]
    (hInv : ∀ n (U : BlockUnitaryFamily (W n + 2) (L n)), (μ n).map (unitaryBlockConjugation U) = μ n)
    (hSupport : ∀ n, ∀ᵐ x ∂μ n, HasPositiveOrientedBlockRepresentatives x)
    (left : I → Bool) {s : ∀ n, I → BandMatrix (W n + 2) (L n) → Fin (Fintype.card (Site (W n + 2) (L n)))}
    (hs : ∀ n j, Measurable (s n j))
    (hsInv : ∀ n j U x, s n j (unitaryBlockConjugation U x) = s n j x)
    {g : ∀ n, BandMatrix (W n + 2) (L n) → X} (hg : ∀ n, Measurable (g n))
    (hgInv : ∀ n U x, g n (unitaryBlockConjugation U x) = g n x)
    {b : ∀ n, BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n, Measurable (b n))
    (hbInv : ∀ n U x, b n (unitaryBlockConjugation U x) = b n x)
    (i : ∀ n, Fin (W n + 2)) {P : ProbabilityMeasure X}
    (hGeom : Tendsto (fun n ↦ observationLaw (μ n) (hg n)) atTop (𝓝 P)) :
    let hCov n := (continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
      (measurable_selectedNormalizedBlockDirections left (hs n) (hb n))
    ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))), StrictMono t ∧ Q.map Prod.fst = P ∧
      (∀ᵐ p ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), p.2 ∈ unitComplexProjectionCovarianceBox I) ∧
      Tendsto (fun n ↦ observationLaw (μ (t n)) ((hg (t n)).prodMk (hCov (t n)))) atTop (𝓝 Q) ∧
      Tendsto (fun n ↦ observationLaw (μ (t n)) ((hg (t n)).prodMk
        (measurable_selectedScaledSameRowEigenlineShares left (hs (t n)) (hb (t n)) (i (t n)))))
        atTop (𝓝 (squaredComplexGaussianMarkedLaw Q)) := by
  intro hCov
  have ha n := measurable_selectedNormalizedBlockDirections left (hs n) (hb n)
  have hNorm n : ∀ᵐ x ∂μ n, ∀ j, directionLengthSq (selectedNormalizedBlockDirections left (s n) (b n) x j) = 1 :=
    (hSupport n).mono fun x hx j ↦ directionLengthSq_selectedNormalizedBlockDirections_eq_one left (s n) (b n) hx j
  obtain ⟨t, Q, ht, hQ, hQS, hWeak⟩ := exists_complexProjectionCovariance_jointSubsequence μ hg ha hNorm hGeom
  let μ' n : Measure (BandMatrix ((W ∘ t) n + 2) ((L ∘ t) n)) := μ (t n)
  let : ∀ n, IsProbabilityMeasure (μ' n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ (t n)))
  refine ⟨t, Q, ht, hQ, hQS, hWeak, ?_⟩
  exact tendsto_selectedScaledSameRowEigenlineShares_with_geometry (W ∘ t) (L ∘ t) (hW.comp ht.tendsto_atTop)
    μ' (fun n ↦ hInv (t n)) (fun n ↦ hSupport (t n)) left (fun n ↦ hs (t n))
    (fun n ↦ hsInv (t n)) (fun n ↦ hg (t n)) (fun n ↦ hgInv (t n))
    (fun n ↦ hb (t n)) (fun n ↦ hbInv (t n)) (fun n ↦ i (t n)) hWeak

end NHBandPoisson
