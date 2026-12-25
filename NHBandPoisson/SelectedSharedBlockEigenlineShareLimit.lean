module

public import NHBandPoisson.SharedBlockProjectionLimit
public import NHBandPoisson.ComplexProjectionCovarianceCompactness

/-! The squared Gaussian limit for selected eigenlines permits arbitrary
block choices, with the supported Gram covariance recording collisions. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

section Readout

variable {n L : ℕ}

local notation "A" => BandMatrix (n + 2) L
local notation "Index" => Fin (Fintype.card (Site (n + 2) L))

def selectedDirectionsSupportedOnBlocks (left : I → Bool) (s : I → A → Index)
    (b : I → A → Fin L) (x : A) : I → Fin L × Fin (n + 2) → ℂ :=
  directionsSupportedOnSelectedBlocks (fun j ↦ b j x) (selectedNormalizedSharedBlockDirections left s b x)

theorem measurable_selectedDirectionsSupportedOnBlocks
    (left : I → Bool) {s : I → A → Index} (hs : ∀ j, Measurable (s j))
    {b : I → A → Fin L} (hb : ∀ j, Measurable (b j)) :
    Measurable (selectedDirectionsSupportedOnBlocks left s b) :=
  measurable_directionsSupportedOnSelectedBlocks (Measurable.of_eval hb)
    (measurable_selectedNormalizedSharedBlockDirections left hs hb)

theorem directionLengthSq_selectedDirectionsSupportedOnBlocks_eq_one
    (left : I → Bool) (s : I → A → Index) (b : I → A → Fin L)
    {x : A} (hx : HasPositiveOrientedBlockRepresentatives x) (j : I) :
    directionLengthSq (selectedDirectionsSupportedOnBlocks left s b x j) = 1 := by
  rw [selectedDirectionsSupportedOnBlocks, directionLengthSq_directionsSupportedOnSelectedBlocks]
  exact directionLengthSq_selectedNormalizedSharedBlockDirections_eq_one left s b hx j

end Readout

set_option maxHeartbeats 4700000 in
theorem tendsto_selectedScaledSharedBlockEigenlineShares_with_geometry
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
    {b : ∀ n, I → BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n j, Measurable (b n j))
    (hbInv : ∀ n j U x, b n j (unitaryBlockConjugation U x) = b n j x)
    (i : ∀ n, Fin (L n) → Fin (W n + 2)) {Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))}
    (hCov : Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk
      ((continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
        (measurable_selectedDirectionsSupportedOnBlocks left (hs n) (hb n))))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk
      (measurable_selectedScaledSharedBlockEigenlineShares left (hs n) (hb n) (i n))))
      atTop (𝓝 (squaredComplexGaussianMarkedLaw Q)) := by
  have h := tendsto_normalizedSharedBlockProjectionFamily_with_geometry W L hW μ hg hb
    (fun n ↦ measurable_selectedNormalizedSharedBlockDirections left (hs n) (hb n)) hCov
  exact h.congr fun n ↦ (observationLaw_selectedScaledSharedBlockEigenlineShares_eq_gaussian
    (μ n) (hInv n) (hSupport n) left (hs n) (hsInv n) (hg n) (hgInv n) (hb n) (hbInv n) (i n)).symm

set_option maxHeartbeats 4900000 in
theorem exists_selectedScaledSharedBlockEigenlineShares_subsequence_of_geometry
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
    {b : ∀ n, I → BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n j, Measurable (b n j))
    (hbInv : ∀ n j U x, b n j (unitaryBlockConjugation U x) = b n j x)
    (i : ∀ n, Fin (L n) → Fin (W n + 2)) {P : ProbabilityMeasure X}
    (hGeom : Tendsto (fun n ↦ observationLaw (μ n) (hg n)) atTop (𝓝 P)) :
    let hCov n := (continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
      (measurable_selectedDirectionsSupportedOnBlocks left (hs n) (hb n))
    ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))), StrictMono t ∧ Q.map Prod.fst = P ∧
      (∀ᵐ p ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), p.2 ∈ unitComplexProjectionCovarianceBox I) ∧
      Tendsto (fun n ↦ observationLaw (μ (t n)) ((hg (t n)).prodMk (hCov (t n)))) atTop (𝓝 Q) ∧
      Tendsto (fun n ↦ observationLaw (μ (t n)) ((hg (t n)).prodMk
        (measurable_selectedScaledSharedBlockEigenlineShares left (hs (t n)) (hb (t n)) (i (t n)))))
        atTop (𝓝 (squaredComplexGaussianMarkedLaw Q)) := by
  intro hCov
  have ha n := measurable_selectedDirectionsSupportedOnBlocks left (hs n) (hb n)
  have hNorm n : ∀ᵐ x ∂μ n, ∀ j, directionLengthSq (selectedDirectionsSupportedOnBlocks left (s n) (b n) x j) = 1 :=
    (hSupport n).mono fun x hx j ↦ directionLengthSq_selectedDirectionsSupportedOnBlocks_eq_one left (s n) (b n) hx j
  obtain ⟨t, Q, ht, hQ, hQS, hWeak⟩ := exists_complexProjectionCovariance_jointSubsequence μ hg ha hNorm hGeom
  let μ' n : Measure (BandMatrix ((W ∘ t) n + 2) ((L ∘ t) n)) := μ (t n)
  let : ∀ n, IsProbabilityMeasure (μ' n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ (t n)))
  refine ⟨t, Q, ht, hQ, hQS, hWeak, ?_⟩
  exact tendsto_selectedScaledSharedBlockEigenlineShares_with_geometry (W ∘ t) (L ∘ t) (hW.comp ht.tendsto_atTop)
    μ' (fun n ↦ hInv (t n)) (fun n ↦ hSupport (t n)) left (fun n ↦ hs (t n))
    (fun n ↦ hsInv (t n)) (fun n ↦ hg (t n)) (fun n ↦ hgInv (t n))
    (fun n ↦ hb (t n)) (fun n ↦ hbInv (t n)) (fun n ↦ i (t n)) hWeak

end NHBandPoisson
