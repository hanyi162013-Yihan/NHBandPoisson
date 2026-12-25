module

public import NHBandPoisson.OrderedHaarBlockReadoutLimit
public import NHBandPoisson.IndependentGaussianProjectionRows
public import NHBandPoisson.ObservationPairWithConstantLimit
public import NHBandPoisson.OrderedEigenlineRowThresholds

/-! When the chosen blocks are asymptotically distinct, the limiting Gram
is the identity and the full ordered row sequence converges along the
original sequence to independent exponential coordinates. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory TopologicalSpace
open scoped Topology Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def standardComplexDirection (i j : I) : ℂ := if i = j then 1 else 0

private theorem complexProjectionGram_standardComplexDirection :
    complexProjectionGram (standardComplexDirection (I := I)) = 1 := by
  ext i j
  rw [complexProjectionGram, Finset.sum_eq_single i]
  · by_cases h : i = j <;> simp [standardComplexDirection, Matrix.one_apply, h, eq_comm]
  · intro k _ hk
    simp [standardComplexDirection, Ne.symm hk]
  · simp

def independentComplexCovariance (I : Type*) [Fintype I] [DecidableEq I] :
    GaussianCovarianceCone (I × Fin 2) :=
  complexProjectionCovarianceCone (1 / 2) (standardComplexDirection (I := I))

theorem independentComplexCovariance_mem_unitGramCovariances :
    independentComplexCovariance I ∈ unitGramCovariances I := by
  apply complexProjectionCovarianceCone_mem_unitGramCovariances
  intro j
  have h := congrFun (congrFun (complexProjectionGram_standardComplexDirection (I := I)) j) j
  rw [complexProjectionGram_diagonal_eq_directionLengthSq] at h
  exact_mod_cast (show (directionLengthSq (standardComplexDirection j) : ℂ) = (1 : ℂ) by simpa using h)

private theorem independentComplexCovariance_cross_eq_zero (j k : I × Fin 2) (h : j.1 ≠ k.1) :
    (independentComplexCovariance I).val j k = 0 := by
  change complexProjectionRealCovariance (1 / 2) standardComplexDirection j k = _
  rw [complexProjectionRealCovariance_eq_complexGram, complexProjectionGram_standardComplexDirection]
  simp [realCovarianceOfComplexGram, Matrix.one_apply, h]

private theorem complexProjectionCovarianceCone_of_injectiveBlocks
    {d L : ℕ} (b : I → Fin L) (a : I → Fin (d + 2) → ℂ) (hB : Injective b)
    (hA : ∀ j, directionLengthSq (a j) = 1) :
    complexProjectionCovarianceCone (1 / 2) (directionsSupportedOnSelectedBlocks b a) =
      independentComplexCovariance I := by
  apply Subtype.ext
  change complexProjectionRealCovariance (1 / 2) (directionsSupportedOnSelectedBlocks b a) =
    complexProjectionRealCovariance (1 / 2) standardComplexDirection
  rw [complexProjectionRealCovariance_eq_complexGram, complexProjectionRealCovariance_eq_complexGram,
    complexProjectionGram_standardComplexDirection]
  congr 1
  ext i j
  by_cases h : i = j
  · subst j
    rw [complexProjectionGram_diagonal_eq_directionLengthSq, directionLengthSq_directionsSupportedOnSelectedBlocks, hA]
    simp
  · rw [complexProjectionGram_directionsSupportedOnSelectedBlocks]
    have hNe : b i ≠ b j := fun he ↦ h (hB he)
    simp [Matrix.one_apply, hNe, h]

def independentUnitExponentialRowsWithGeometryLaw {X : Type*} [MeasurableSpace X] (P : ProbabilityMeasure X) :
    ProbabilityMeasure (X × (ℕ → I → ℝ)) :=
  ⟨(P : Measure X).prod (independentUnitExponentialRowsLaw I), inferInstance⟩

theorem ae_map_independentComplexCovariance {X : Type*} [MeasurableSpace X] (P : ProbabilityMeasure X) :
    ∀ᵐ q ∂(P.map (fun (x : X) ↦ (x, independentComplexCovariance I)) : Measure (X × GaussianCovarianceCone (I × Fin 2))),
      q.2 = independentComplexCovariance I := by
  have hJ : Measurable (fun x : X ↦ (x, independentComplexCovariance I)) := measurable_id.prodMk measurable_const
  change ∀ᵐ q ∂(P : Measure X).map (fun x ↦ (x, independentComplexCovariance I)), q.2 = independentComplexCovariance I
  exact (ae_map_iff hJ.aemeasurable (measurableSet_eq_fun measurable_snd measurable_const)).mpr
    (ae_of_all _ fun _ ↦ rfl)

private theorem orderedSquaredGaussianProjectionRowsWithGeometryLaw_map_independentComplexCovariance
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (P : ProbabilityMeasure X) :
    orderedSquaredGaussianProjectionRowsWithGeometryLaw (P.map (fun x ↦ (x, independentComplexCovariance I))) =
      independentUnitExponentialRowsWithGeometryLaw P := by
  let B := GaussianCovarianceCone (I × Fin 2)
  let c := independentComplexCovariance I
  let J (x : X) := (x, c)
  let Q := P.map J
  have hJ : Measurable J := measurable_id.prodMk measurable_const
  have hQ : ∀ᵐ q ∂(Q : Measure (X × B)), q.2 = c := ae_map_independentComplexCovariance P
  have hProd := orderedSquaredGaussianProjectionRowsWithGeometryLaw_eq_independent_product Q
    (hQ.mono fun _ h ↦ by
      rw [h]
      exact ⟨independentComplexCovariance_mem_unitGramCovariances, independentComplexCovariance_cross_eq_zero⟩)
  have hQFst : (Q : Measure (X × B)).map Prod.fst = P := by
    change ((P : Measure X).map J).map Prod.fst = _
    rw [Measure.map_map measurable_fst hJ, show Prod.fst ∘ J = id from rfl, Measure.map_id]
  exact ProbabilityMeasure.toMeasure_injective
    (hProd.trans (congrArg (fun M ↦ M.prod (independentUnitExponentialRowsLaw I)) hQFst))

set_option maxHeartbeats 7000000 in
theorem tendsto_selectedBlockCovariance_with_geometry_of_distinctBlocks
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetrizableSpace X] [SecondCountableTopology X]
    (W L : ℕ → ℕ) (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {g : ∀ n, Ω n → X} (hg : ∀ n, Measurable (g n))
    {b : ∀ n, Ω n → I → Fin (L n)} (hb : ∀ n, Measurable (b n))
    (hDistinct : Tendsto (fun n ↦ (μ n).real {x | ¬ Injective (b n x)}) atTop (𝓝 0))
    {a : ∀ n, Ω n → I → Fin (W n + 2) → ℂ} (ha : ∀ n, Measurable (a n))
    (hNorm : ∀ n, ∀ᵐ x ∂μ n, ∀ j, directionLengthSq (a n x j) = 1)
    {P : ProbabilityMeasure X}
    (hGeom : Tendsto (fun n ↦ observationLaw (μ n) (hg n)) atTop (𝓝 P)) :
    let hD n := (continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
      (measurable_directionsSupportedOnSelectedBlocks (hb n) (measurable_conjugateBlockDirections (ha n)))
    Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk (hD n))) atTop
      (𝓝 (P.map (fun x ↦ (x, independentComplexCovariance I)))) := by
  intro hD
  let B := GaussianCovarianceCone (I × Fin 2)
  let c := independentComplexCovariance I
  let D (n : ℕ) (x : Ω n) :=
    complexProjectionCovarianceCone (1 / 2) (directionsSupportedOnSelectedBlocks (b n x) (conjugateBlockDirections (a n) x))
  let : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric X
  let : PseudoMetricSpace B := pseudoMetrizableSpacePseudoMetric B
  have hFar ε (hε : 0 < ε) : Tendsto (fun n ↦ (μ n).real {x | ε < dist (D n x) c}) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hDistinct
    apply ENNReal.toReal_mono (measure_ne_top (μ n) _)
    apply measure_mono_ae
    filter_upwards [hNorm n] with x hx hDist
    intro hInj
    have hDConst : D n x = c := complexProjectionCovarianceCone_of_injectiveBlocks (b n x)
      (conjugateBlockDirections (a n) x) hInj (fun j ↦ (directionLengthSq_conj (a n x j)).trans (hx j))
    change ε < dist (D n x) c at hDist
    rw [hDConst, dist_self] at hDist
    exact hε.not_gt hDist
  exact tendsto_pairObservationLaw_of_constant_second μ hg hD P c hGeom hFar

set_option maxHeartbeats 12800000 in
theorem tendsto_orderedCoordinateReadout_of_distinctBlocks
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetrizableSpace X] [SecondCountableTopology X]
    (W L : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (act : ∀ n, BlockUnitaryFamily (W n + 2) (L n) → Ω n → Ω n)
    (hAct : ∀ n, Measurable (fun p : Ω n × BlockUnitaryFamily (W n + 2) (L n) ↦ act n p.2 p.1))
    (hInv : ∀ n U, (μ n).map (act n U) = μ n)
    {g : ∀ n, Ω n → X} (hg : ∀ n, Measurable (g n)) (hgInv : ∀ n U x, g n (act n U x) = g n x)
    {b : ∀ n, Ω n → I → Fin (L n)} (hb : ∀ n, Measurable (b n))
    (hDistinct : Tendsto (fun n ↦ (μ n).real {x | ¬ Injective (b n x)}) atTop (𝓝 0))
    {a : ∀ n, Ω n → I → Fin (W n + 2) → ℂ} (ha : ∀ n, Measurable (a n))
    (hNorm : ∀ n, ∀ᵐ x ∂μ n, ∀ j, directionLengthSq (a n x j) = 1)
    {F : ∀ n, Ω n → ℕ → I → ℝ} (hF : ∀ n, Measurable (F n))
    (hRotate : ∀ n, ∀ᵐ x ∂μ n, ∀ U (r : Fin (W n + 2)) j,
      F n (act n U x) r.val j = ((W n + 2 : ℕ) : ℝ) * unitaryRotatedCoordinateShare (a n x j) r (U (b n x j)))
    {P : ProbabilityMeasure X}
    (hGeom : Tendsto (fun n ↦ observationLaw (μ n) (hg n)) atTop (𝓝 P)) :
    Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk (hF n))) atTop
      (𝓝 (independentUnitExponentialRowsWithGeometryLaw (I := I) P)) := by
  have hCov := tendsto_selectedBlockCovariance_with_geometry_of_distinctBlocks W L μ hg hb hDistinct ha hNorm hGeom
  have hRows := tendsto_orderedCoordinateReadout_of_haar W L hW μ act hAct hInv hg hgInv hb ha hF hRotate hCov
  change Tendsto _ atTop (𝓝 (orderedSquaredGaussianProjectionRowsWithGeometryLaw
    (P.map (fun x ↦ (x, independentComplexCovariance I))))) at hRows
  rw [orderedSquaredGaussianProjectionRowsWithGeometryLaw_map_independentComplexCovariance P] at hRows
  exact hRows

set_option maxHeartbeats 6200000 in
theorem tendsto_eigenlineRowThresholdLabel_of_independentWeak
    {X K : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace K] [DiscreteTopology K] [Countable K] [MeasurableSpace K] [BorelSpace K] [DiscreteMeasurableSpace K]
    (P : ℕ → ProbabilityMeasure (X × (ℕ → I → ℝ))) (Q : ProbabilityMeasure X)
    (hWeak : Tendsto P atTop (𝓝 (independentUnitExponentialRowsWithGeometryLaw Q)))
    {c : X → K} (hc : Continuous c) {k : ℕ} (r : Fin k → ℕ) (i : Fin k → I) (b : Fin k → ℝ) :
    let U := eigenlineRowThresholdLabel c r i b
    let hU := measurable_eigenlineRowThresholdLabel hc.measurable r i b
    let ν : Measure (X × (ℕ → I → ℝ)) := independentUnitExponentialRowsWithGeometryLaw (I := I) Q
    TendstoUniformly (fun n E ↦ ((P n : Measure (X × (ℕ → I → ℝ))).map U).real E)
      (fun E ↦ (ν.map U).real E) atTop ∧
    ∀ E : Set (K × (Fin k → Bool)), 0 < ν.real (U ⁻¹' E) →
      (∀ᶠ n in atTop, 0 < (P n : Measure (X × (ℕ → I → ℝ))).real (U ⁻¹' E)) ∧
      Tendsto (fun n ↦ conditionedObservationLaw (P n : Measure (X × (ℕ → I → ℝ)))
        (measurable_id.prodMk hU) (U ⁻¹' E))
        atTop (𝓝 (conditionedObservationLaw ν (measurable_id.prodMk hU) (U ⁻¹' E))) := by
  let Q' := Q.map (fun x ↦ (x, independentComplexCovariance I))
  have hQ' : ∀ᵐ p ∂(Q' : Measure (X × GaussianCovarianceCone (I × Fin 2))), p.2 ∈ unitGramCovariances I :=
    (ae_map_independentComplexCovariance (I := I) Q).mono fun _ h ↦ h ▸ independentComplexCovariance_mem_unitGramCovariances
  have hId : orderedSquaredGaussianProjectionRowsWithGeometryLaw Q' = independentUnitExponentialRowsWithGeometryLaw Q :=
    orderedSquaredGaussianProjectionRowsWithGeometryLaw_map_independentComplexCovariance Q
  have h := tendsto_eigenlineRowThresholdLabel_of_weak P Q' hQ' (hId.symm ▸ hWeak) hc r i b
  simpa only [hId] using h

end NHBandPoisson
