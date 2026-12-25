module

public import NHBandPoisson.SelectedMultiRowEigenlineShares
public import NHBandPoisson.ComplexProjectionCovarianceCompactness

/-! The square-modulus marks of finitely many distinct rows in a common
block converge jointly along any convergent invariant Gram subsequence. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

def squaredGaussianProjectionRowsReadout
    (p : (X × GaussianCovarianceCone (I × Fin 2)) × (R → EuclideanSpace ℝ (I × Fin 2))) :
    X × Matrix R I ℝ :=
  (p.1.1, squaredProjectionRows (gaussianComplexProjectionRowsReadout p).2)

theorem continuous_squaredGaussianProjectionRowsReadout :
    Continuous (squaredGaussianProjectionRowsReadout (X := X) (R := R) (I := I)) :=
  (continuous_fst.comp continuous_fst).prodMk
    (continuous_squaredProjectionRows.comp (continuous_snd.comp continuous_gaussianComplexProjectionRowsReadout))

def squaredGaussianProjectionRowsWithGeometryLaw (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))) :
    ProbabilityMeasure (X × Matrix R I ℝ) :=
  observationLaw ((Q : Measure (X × GaussianCovarianceCone (I × Fin 2))).prod
    (Measure.pi (fun _ : R ↦ stdGaussian (EuclideanSpace ℝ (I × Fin 2)))))
    continuous_squaredGaussianProjectionRowsReadout.measurable

set_option maxHeartbeats 6900000 in
theorem tendsto_selectedScaledMultiRowEigenlineShares_with_geometry [PseudoMetrizableSpace X]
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
    (e : ∀ n, R ↪ Fin (W n + 2)) {Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))}
    (hCov : Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk
      ((continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
        (measurable_conjSelectedNormalizedBlockDirections left (hs n) (hb n))))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk
      (measurable_selectedScaledMultiRowEigenlineShares left (hs n) (hb n) (e n))))
      atTop (𝓝 (squaredGaussianProjectionRowsWithGeometryLaw Q)) := by
  let a n := conjSelectedNormalizedBlockDirections left (s n) (b n)
  have ha n : Measurable (a n) := measurable_conjSelectedNormalizedBlockDirections left (hs n) (hb n)
  have h := tendsto_scaledHaarProjectionRows_with_geometry (fun n ↦ W n + 2)
    ((tendsto_add_atTop_nat 2).comp hW) (fun n ↦ by omega) e μ hg ha hCov
  let T (p : X × Matrix R I ℂ) := (p.1, squaredProjectionRows p.2)
  have hT : Continuous T := continuous_fst.prodMk (continuous_squaredProjectionRows.comp continuous_snd)
  have hMap := (ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp h
  have hLim : (gaussianComplexProjectionRowsWithGeometryLaw (R := R) Q).map T =
      squaredGaussianProjectionRowsWithGeometryLaw Q := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map hT.measurable continuous_gaussianComplexProjectionRowsReadout.measurable
  rw [hLim] at hMap
  refine hMap.congr fun n ↦ ?_
  rw [observationLaw_selectedScaledMultiRowEigenlineShares_eq_haar (μ n) (hInv n) (hSupport n)
    left (hs n) (hsInv n) (hg n) (hgInv n) (hb n) (hbInv n) (e n)]
  exact ProbabilityMeasure.toMeasure_injective (Measure.map_map hT.measurable
    (((hg n).comp measurable_fst).prodMk ((continuous_scaledHaarProjectionRows_joint (e n)).measurable.comp
      (((ha n).comp measurable_fst).prodMk measurable_snd))))

set_option maxHeartbeats 5800000 in
theorem exists_selectedScaledMultiRowEigenlineShares_subsequence_of_geometry
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (W L : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (μ : ∀ n, Measure (BandMatrix (W n + 2) (L n))) [∀ n, IsProbabilityMeasure (μ n)]
    (hInv : ∀ n (U : BlockUnitaryFamily (W n + 2) (L n)), (μ n).map (unitaryBlockConjugation U) = μ n)
    (hSupport : ∀ n, ∀ᵐ x ∂μ n, HasPositiveOrientedBlockRepresentatives x)
    (left : I → Bool) {s : ∀ n, I → BandMatrix (W n + 2) (L n) → Fin (Fintype.card (Site (W n + 2) (L n)))}
    (hs : ∀ n j, Measurable (s n j))
    (hsInv : ∀ n j U x, s n j (unitaryBlockConjugation U x) = s n j x)
    {g : ∀ n, BandMatrix (W n + 2) (L n) → Y} (hg : ∀ n, Measurable (g n))
    (hgInv : ∀ n U x, g n (unitaryBlockConjugation U x) = g n x)
    {b : ∀ n, BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n, Measurable (b n))
    (hbInv : ∀ n U x, b n (unitaryBlockConjugation U x) = b n x)
    (e : ∀ n, R ↪ Fin (W n + 2)) {P : ProbabilityMeasure Y}
    (hGeom : Tendsto (fun n ↦ observationLaw (μ n) (hg n)) atTop (𝓝 P)) :
    let hCov n := (continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
      (measurable_conjSelectedNormalizedBlockDirections left (hs n) (hb n))
    ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (Y × GaussianCovarianceCone (I × Fin 2))), StrictMono t ∧ Q.map Prod.fst = P ∧
      (∀ᵐ p ∂(Q : Measure (Y × GaussianCovarianceCone (I × Fin 2))), p.2 ∈ unitComplexProjectionCovarianceBox I) ∧
      Tendsto (fun n ↦ observationLaw (μ (t n)) ((hg (t n)).prodMk (hCov (t n)))) atTop (𝓝 Q) ∧
      Tendsto (fun n ↦ observationLaw (μ (t n)) ((hg (t n)).prodMk
        (measurable_selectedScaledMultiRowEigenlineShares left (hs (t n)) (hb (t n)) (e (t n)))))
        atTop (𝓝 (squaredGaussianProjectionRowsWithGeometryLaw Q)) := by
  intro hCov
  have ha n := measurable_conjSelectedNormalizedBlockDirections left (hs n) (hb n)
  have hNorm n : ∀ᵐ x ∂μ n, ∀ j, directionLengthSq (conjSelectedNormalizedBlockDirections left (s n) (b n) x j) = 1 :=
    (hSupport n).mono fun x hx j ↦ directionLengthSq_conjSelectedNormalizedBlockDirections_eq_one left (s n) (b n) hx j
  obtain ⟨t, Q, ht, hQ, hQS, hWeak⟩ := exists_complexProjectionCovariance_jointSubsequence μ hg ha hNorm hGeom
  let μ' n : Measure (BandMatrix ((W ∘ t) n + 2) ((L ∘ t) n)) := μ (t n)
  let : ∀ n, IsProbabilityMeasure (μ' n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ (t n)))
  refine ⟨t, Q, ht, hQ, hQS, hWeak, ?_⟩
  exact tendsto_selectedScaledMultiRowEigenlineShares_with_geometry (W ∘ t) (L ∘ t) (hW.comp ht.tendsto_atTop)
    μ' (fun n ↦ hInv (t n)) (fun n ↦ hSupport (t n)) left (fun n ↦ hs (t n))
    (fun n ↦ hsInv (t n)) (fun n ↦ hg (t n)) (fun n ↦ hgInv (t n))
    (fun n ↦ hb (t n)) (fun n ↦ hbInv (t n)) (fun n ↦ e (t n)) hWeak

end NHBandPoisson
