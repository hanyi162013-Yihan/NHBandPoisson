module

public import NHBandPoisson.OrderedHaarBlockReadoutLimit

/-! Extract a joint limit of the geometry, block coincidence, and
covariance for ordered Haar block coordinate readouts. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 12600000 in
theorem exists_orderedCoordinateReadout_with_coincidence_subsequence
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (W L : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (act : ∀ n, BlockUnitaryFamily (W n + 2) (L n) → Ω n → Ω n)
    (hAct : ∀ n, Measurable (fun p : Ω n × BlockUnitaryFamily (W n + 2) (L n) ↦ act n p.2 p.1))
    (hInv : ∀ n U, (μ n).map (act n U) = μ n)
    {g : ∀ n, Ω n → X} (hg : ∀ n, Measurable (g n)) (hgInv : ∀ n U x, g n (act n U x) = g n x)
    {b : ∀ n, I → Ω n → Fin (L n)} (hb : ∀ n j, Measurable (b n j))
    (hbInv : ∀ n j U x, b n j (act n U x) = b n j x)
    {a : ∀ n, Ω n → I → Fin (W n + 2) → ℂ} (ha : ∀ n, Measurable (a n))
    (hNorm : ∀ n, ∀ᵐ x ∂μ n, ∀ j, directionLengthSq (a n x j) = 1)
    {F : ∀ n, Ω n → ℕ → I → ℝ} (hF : ∀ n, Measurable (F n))
    (hRotate : ∀ n, ∀ᵐ x ∂μ n, ∀ U (r : Fin (W n + 2)) j,
      F n (act n U x) r.val j = ((W n + 2 : ℕ) : ℝ) * unitaryRotatedCoordinateShare (a n x j) r (U (b n j x)))
    {P : ProbabilityMeasure X}
    (hGeom : Tendsto (fun n ↦ observationLaw (μ n) (hg n)) atTop (𝓝 P)) :
    let hC n := (hg n).prodMk (measurable_blockCoincidence (hb n))
    let hK n := (continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
      (measurable_directionsSupportedOnSelectedBlocks (measurable_pi_iff.mpr (hb n))
        (measurable_conjugateBlockDirections (ha n)))
    let Z := (X × BlockCoincidenceMatrix I) × GaussianCovarianceCone (I × Fin 2)
    ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure Z), StrictMono t ∧ Q.map (fun p ↦ p.1.1) = P ∧
      (∀ᵐ p ∂(Q : Measure Z), p.2 ∈ unitGramCovariances I ∧
        (p.1.2, p.2) ∈ compatibleBlockCoincidenceCovariance I) ∧
      Tendsto (fun n ↦ observationLaw (μ (t n)) ((hC (t n)).prodMk (hK (t n)))) atTop (𝓝 Q) ∧
      Tendsto (fun n ↦ observationLaw (μ (t n)) ((hC (t n)).prodMk (hF (t n)))) atTop
        (𝓝 (orderedSquaredGaussianProjectionRowsWithGeometryLaw Q)) := by
  intro hC hK Z
  let Y := X × BlockCoincidenceMatrix I
  let := upgradeIsCompletelyMetrizable (BlockCoincidenceMatrix I)
  let U n := observationLaw (μ n) (hC n)
  have hProj n : (U n).map Prod.fst = observationLaw (μ n) (hg n) :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_map measurable_fst (hC n))
  obtain ⟨v, P', hv, hRP, hRWeak⟩ := exists_probabilityMeasure_prod_subsequence_of_compact_snd U P
    (hGeom.congr fun n ↦ (hProj n).symm) (univ : Set (BlockCoincidenceMatrix I)) isCompact_univ
    (fun _ ↦ ae_of_all _ fun _ ↦ mem_univ _)
  let D n (x : Ω n) := directionsSupportedOnSelectedBlocks (fun j ↦ b n j x) (conjugateBlockDirections (a n) x)
  have hD n : Measurable (D n) := measurable_directionsSupportedOnSelectedBlocks (measurable_pi_iff.mpr (hb n))
    (measurable_conjugateBlockDirections (ha n))
  have hDNorm n : ∀ᵐ x ∂μ n, ∀ j, directionLengthSq (D n x j) = 1 := by
    filter_upwards [hNorm n] with x hx
    intro j
    exact (directionLengthSq_directionsSupportedOnSelectedBlocks _ _ j).trans
      ((directionLengthSq_conj (a n x j)).trans (hx j))
  let μv n : Measure (Ω (v n)) := μ (v n)
  let : ∀ n, IsProbabilityMeasure (μv n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ (v n)))
  obtain ⟨u, Q, hu, hQR, _, hWeak⟩ := exists_complexProjectionCovariance_jointSubsequence μv
    (fun n ↦ hC (v n)) (fun n ↦ hD (v n)) (fun n ↦ hDNorm (v n)) hRWeak
  let t := v ∘ u
  have ht : StrictMono t := hv.comp hu
  have hQProj : Q.map (fun p ↦ p.1.1) = P := by
    calc
      Q.map (fun p ↦ p.1.1) = (Q.map Prod.fst).map Prod.fst := by
        apply ProbabilityMeasure.toMeasure_injective
        exact (Measure.map_map measurable_fst measurable_fst).symm
      _ = _ := by rw [hQR, hRP]
  let μt n : Measure (Ω (t n)) := μ (t n)
  let : ∀ n, IsProbabilityMeasure (μt n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ (t n)))
  have hUnit : ∀ᵐ p ∂(Q : Measure Z), p.2 ∈ unitGramCovariances I :=
    ae_unitGramCovariance_of_projection_weak_limit μt (fun n ↦ hC (t n)) (fun n ↦ hD (t n))
      (fun n ↦ hDNorm (t n)) hWeak
  let S (p : Z) := (p.1.2, p.2)
  have hS : Continuous S := (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have hClosed := isClosed_compatibleBlockCoincidenceCovariance (I := I) |>.preimage hS
  have hCompat n : ∀ᵐ p ∂(observationLaw (μ (t n)) ((hC (t n)).prodMk (hK (t n))) : Measure Z),
      p ∈ S ⁻¹' compatibleBlockCoincidenceCovariance I := by
    apply (ae_map_iff ((hC (t n)).prodMk (hK (t n))).aemeasurable hClosed.measurableSet).mpr
    exact ae_of_all _ fun x ↦ blockCoincidence_covariance_mem_compatible
      (fun j ↦ b (t n) j x) (conjugateBlockDirections (a (t n)) x)
  have hQCompat : ∀ᵐ p ∂(Q : Measure Z), p ∈ S ⁻¹' compatibleBlockCoincidenceCovariance I :=
    ae_mem_closed_of_tendsto_probabilityMeasure hClosed hWeak hCompat
  refine ⟨t, Q, ht, hQProj, hUnit.and hQCompat, hWeak, ?_⟩
  have hCInv n V x : (g (t n) (act (t n) V x), blockCoincidence (fun j ↦ b (t n) j (act (t n) V x))) =
      (g (t n) x, blockCoincidence (fun j ↦ b (t n) j x)) :=
    Prod.ext (hgInv (t n) V x) (congrArg blockCoincidence (funext fun j ↦ hbInv (t n) j V x))
  exact tendsto_orderedCoordinateReadout_of_haar
    (W ∘ t) (L ∘ t) (hW.comp ht.tendsto_atTop) μt (fun n ↦ act (t n)) (fun n ↦ hAct (t n)) (fun n ↦ hInv (t n))
    (fun n ↦ hC (t n)) hCInv (fun n ↦ measurable_pi_iff.mpr (hb (t n))) (fun n ↦ ha (t n))
    (fun n ↦ hF (t n)) (fun n ↦ hRotate (t n)) hWeak

end NHBandPoisson
