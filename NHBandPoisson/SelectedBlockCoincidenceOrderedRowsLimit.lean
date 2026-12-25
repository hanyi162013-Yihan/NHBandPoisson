module

public import NHBandPoisson.SelectedBlockCoincidenceMultiRowLimit
public import NHBandPoisson.OrderedSharedBlockEigenlineRowsLimit
public import NHBandPoisson.UnitComplexGramLimitSupport

/-! One unit-diagonal Gram subsequence gives the ordered marked limit
for any block-unitarily invariant ensemble with convergent geometry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 6600000 in
theorem exists_orderedSelectedScaledSharedBlockEigenlineRows_with_coincidence_subsequence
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
    {P : ProbabilityMeasure X}
    (hGeom : Tendsto (fun n ↦ observationLaw (μ n) (hg n)) atTop (𝓝 P)) :
    let hC n := (hg n).prodMk (measurable_blockCoincidence (hb n))
    let hK n := (continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
      (measurable_directionsSupportedOnSelectedBlocks (measurable_pi_iff.mpr (hb n))
        (measurable_conjSelectedNormalizedSharedBlockDirections left (hs n) (hb n)))
    let Z := (X × BlockCoincidenceMatrix I) × GaussianCovarianceCone (I × Fin 2)
    ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure Z), StrictMono t ∧ Q.map (fun p ↦ p.1.1) = P ∧
      (∀ᵐ p ∂(Q : Measure Z), p.2 ∈ unitGramCovariances I ∧
        (p.1.2, p.2) ∈ compatibleBlockCoincidenceCovariance I) ∧
      Tendsto (fun n ↦ observationLaw (μ (t n)) ((hC (t n)).prodMk (hK (t n)))) atTop (𝓝 Q) ∧
      Tendsto (fun n ↦ observationLaw (μ (t n)) ((hC (t n)).prodMk
        (measurable_orderedSelectedScaledSharedBlockEigenlineRows left (hs (t n)) (hb (t n)))))
        atTop (𝓝 (orderedSquaredGaussianProjectionRowsWithGeometryLaw Q)) := by
  intro hC hK Z
  let X' := X × BlockCoincidenceMatrix I
  let := upgradeIsCompletelyMetrizable (BlockCoincidenceMatrix I)
  let e₀ (n : ℕ) (_ : Fin (L n)) : Fin 0 ↪ Fin (W n + 2) := finiteRowPrefixEmbedding (Nat.zero_le _)
  obtain ⟨t, Q, ht, hQ, hSupp, hCov, _⟩ :=
    exists_selectedScaledSharedBlockMultiRowShares_with_coincidence_subsequence W L hW
      μ hInv hSupport left hs hsInv hg hgInv hb hbInv e₀ hGeom
  let T (n : ℕ) (x : BandMatrix (W (t n) + 2) (L (t n))) :=
    directionsSupportedOnSelectedBlocks (fun j ↦ b (t n) j x)
      (conjSelectedNormalizedSharedBlockDirections left (s (t n)) (b (t n)) x)
  have hT n : Measurable (T n) := measurable_directionsSupportedOnSelectedBlocks
    (measurable_pi_iff.mpr (hb (t n))) (measurable_conjSelectedNormalizedSharedBlockDirections left (hs (t n)) (hb (t n)))
  let μ' n : Measure (BandMatrix ((W ∘ t) n + 2) ((L ∘ t) n)) := μ (t n)
  let : ∀ n, IsProbabilityMeasure (μ' n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ (t n)))
  have hNorm n : ∀ᵐ x ∂μ' n, ∀ j, directionLengthSq (T n x j) = 1 := by
    filter_upwards [hSupport (t n)] with x hx
    intro j
    exact (directionLengthSq_directionsSupportedOnSelectedBlocks _ _ j).trans
      (directionLengthSq_conjSelectedNormalizedSharedBlockDirections_eq_one left (s (t n)) (b (t n)) hx j)
  have hUnit : ∀ᵐ p ∂(Q : Measure Z), p.2 ∈ unitGramCovariances I :=
    ae_unitGramCovariance_of_projection_weak_limit μ' (fun n ↦ hC (t n)) hT hNorm hCov
  have hCInv n (V : BlockUnitaryFamily ((W ∘ t) n + 2) ((L ∘ t) n))
      (x : BandMatrix ((W ∘ t) n + 2) ((L ∘ t) n)) :
      (g (t n) (unitaryBlockConjugation V x), blockCoincidence (fun j ↦ b (t n) j (unitaryBlockConjugation V x))) =
        (g (t n) x, blockCoincidence (fun j ↦ b (t n) j x)) :=
    Prod.ext (hgInv (t n) V x) (congrArg blockCoincidence (funext fun j ↦ hbInv (t n) j V x))
  refine ⟨t, Q, ht, hQ, hUnit.and (hSupp.mono fun _ h ↦ h.2), hCov, ?_⟩
  exact tendsto_orderedSelectedScaledSharedBlockEigenlineRows_with_geometry
    (W ∘ t) (L ∘ t) (hW.comp ht.tendsto_atTop) μ' (fun n ↦ hInv (t n)) (fun n ↦ hSupport (t n))
    left (fun n ↦ hs (t n)) (fun n ↦ hsInv (t n)) (fun n ↦ hC (t n)) hCInv
    (fun n ↦ hb (t n)) (fun n ↦ hbInv (t n)) hCov

end NHBandPoisson
