module

public import NHBandPoisson.SelectedSharedBlockMultiRowLimit
public import NHBandPoisson.BlockCoincidenceCovariance

/-! The joint limit can retain the block-coincidence matrix. Its
covariance has zero entries across distinct blocks on this observation. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

set_option maxHeartbeats 6600000 in
theorem exists_selectedScaledSharedBlockMultiRowShares_with_coincidence_subsequence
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
    (e : ∀ n, Fin (L n) → R ↪ Fin (W n + 2)) {P : ProbabilityMeasure X}
    (hGeom : Tendsto (fun n ↦ observationLaw (μ n) (hg n)) atTop (𝓝 P)) :
    let hC n := (hg n).prodMk (measurable_blockCoincidence (hb n))
    let hK n := (continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
      (measurable_directionsSupportedOnSelectedBlocks (measurable_pi_iff.mpr (hb n))
        (measurable_conjSelectedNormalizedSharedBlockDirections left (hs n) (hb n)))
    let Z := (X × BlockCoincidenceMatrix I) × GaussianCovarianceCone (I × Fin 2)
    ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure Z), StrictMono t ∧ Q.map (fun p ↦ p.1.1) = P ∧
      (∀ᵐ p ∂(Q : Measure Z), p.2 ∈ unitComplexProjectionCovarianceBox I ∧
        (p.1.2, p.2) ∈ compatibleBlockCoincidenceCovariance I) ∧
      Tendsto (fun n ↦ observationLaw (μ (t n)) ((hC (t n)).prodMk (hK (t n)))) atTop (𝓝 Q) ∧
      Tendsto (fun n ↦ observationLaw (μ (t n)) ((hC (t n)).prodMk
        (measurable_selectedScaledSharedBlockMultiRowShares left (hs (t n)) (hb (t n)) (e (t n)))))
        atTop (𝓝 (squaredGaussianProjectionRowsWithGeometryLaw Q)) := by
  intro hC hK Z
  let Y := X × BlockCoincidenceMatrix I
  let := upgradeIsCompletelyMetrizable (BlockCoincidenceMatrix I)
  let U n := observationLaw (μ n) (hC n)
  have hProj n : (U n).map Prod.fst = observationLaw (μ n) (hg n) :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_map measurable_fst (hC n))
  have hProjWeak : Tendsto (fun n ↦ (U n).map Prod.fst) atTop (𝓝 P) :=
    hGeom.congr fun n ↦ (hProj n).symm
  obtain ⟨a, P', ha, hRP, hRWeak⟩ := exists_probabilityMeasure_prod_subsequence_of_compact_snd U P
    hProjWeak (univ : Set (BlockCoincidenceMatrix I)) isCompact_univ (fun _ ↦ ae_of_all _ fun _ ↦ mem_univ _)
  let μ' n : Measure (BandMatrix ((W ∘ a) n + 2) ((L ∘ a) n)) := μ (a n)
  let : ∀ n, IsProbabilityMeasure (μ' n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ (a n)))
  have hCInv n (V : BlockUnitaryFamily ((W ∘ a) n + 2) ((L ∘ a) n))
      (x : BandMatrix ((W ∘ a) n + 2) ((L ∘ a) n)) :
      (g (a n) (unitaryBlockConjugation V x), blockCoincidence (fun j ↦ b (a n) j (unitaryBlockConjugation V x))) =
        (g (a n) x, blockCoincidence (fun j ↦ b (a n) j x)) :=
    Prod.ext (hgInv (a n) V x) (congrArg blockCoincidence (funext fun j ↦ hbInv (a n) j V x))
  obtain ⟨u, Q, hu, hQR, hBox, hWeak, hMarks⟩ := exists_selectedScaledSharedBlockMultiRowShares_subsequence_of_geometry
    (W ∘ a) (L ∘ a) (hW.comp ha.tendsto_atTop) μ'
    (fun n ↦ hInv (a n)) (fun n ↦ hSupport (a n)) left (fun n ↦ hs (a n)) (fun n ↦ hsInv (a n))
    (fun n ↦ hC (a n)) hCInv (fun n ↦ hb (a n)) (fun n ↦ hbInv (a n)) (fun n ↦ e (a n)) hRWeak
  let t := a ∘ u
  have hQProj : Q.map (fun p ↦ p.1.1) = P := by
    calc
      Q.map (fun p ↦ p.1.1) = (Q.map Prod.fst).map Prod.fst := by
        apply ProbabilityMeasure.toMeasure_injective
        exact (Measure.map_map measurable_fst measurable_fst).symm
      _ = _ := by rw [hQR, hRP]
  let T (p : Z) := (p.1.2, p.2)
  have hT : Continuous T := (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have hClosed := isClosed_compatibleBlockCoincidenceCovariance (I := I) |>.preimage hT
  have hCompat n : ∀ᵐ p ∂(observationLaw (μ (t n)) ((hC (t n)).prodMk (hK (t n))) : Measure Z),
      p ∈ T ⁻¹' compatibleBlockCoincidenceCovariance I := by
    apply (ae_map_iff ((hC (t n)).prodMk (hK (t n))).aemeasurable hClosed.measurableSet).mpr
    exact ae_of_all _ fun x ↦ blockCoincidence_covariance_mem_compatible
      (fun j ↦ b (t n) j x) (conjSelectedNormalizedSharedBlockDirections left (s (t n)) (b (t n)) x)
  have hQCompat : ∀ᵐ p ∂(Q : Measure Z), p ∈ T ⁻¹' compatibleBlockCoincidenceCovariance I :=
    ae_mem_closed_of_tendsto_probabilityMeasure hClosed hWeak hCompat
  exact ⟨t, Q, ha.comp hu, hQProj, hBox.and hQCompat, hWeak, hMarks⟩

end NHBandPoisson
