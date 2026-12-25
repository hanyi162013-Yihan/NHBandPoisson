module

public import NHBandPoisson.ComplexGaussianProjectionLimit
public import NHBandPoisson.GroupedPowerCovarianceSupport

/-! A unit direction family has width-independent covariance bounds,
so tightness of geometry yields a converging joint subsequence. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def unitComplexProjectionCovarianceBox (I : Type*) [Fintype I] [DecidableEq I] :
    Set (GaussianCovarianceCone (I × Fin 2)) :=
  gaussianCovarianceEntryBox (fun _ _ ↦ (1 / 2 : ℝ))

theorem isCompact_unitComplexProjectionCovarianceBox :
    IsCompact (unitComplexProjectionCovarianceBox I) :=
  isCompact_gaussianCovarianceEntryBox _

set_option maxHeartbeats 3500000 in
theorem exists_complexProjectionCovariance_jointSubsequence
    {Ω J : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
    {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {g : ∀ n, Ω n → X} (hg : ∀ n, Measurable (g n))
    {a : ∀ n, Ω n → I → J n → ℂ} (ha : ∀ n, Measurable (a n))
    (hNorm : ∀ n, ∀ᵐ x ∂μ n, ∀ j, directionLengthSq (a n x j) = 1)
    {P : ProbabilityMeasure X} (hGeom : Tendsto (fun n ↦ observationLaw (μ n) (hg n)) atTop (𝓝 P)) :
    let hK n := (continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp (ha n)
    ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))),
      StrictMono t ∧ Q.map Prod.fst = P ∧
      (∀ᵐ p ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), p.2 ∈ unitComplexProjectionCovarianceBox I) ∧
      Tendsto (fun n ↦ observationLaw (μ (t n)) ((hg (t n)).prodMk (hK (t n)))) atTop (𝓝 Q) := by
  intro hK
  let K := unitComplexProjectionCovarianceBox I
  have hCompact : IsCompact K := isCompact_unitComplexProjectionCovarianceBox
  let U n := observationLaw (μ n) ((hg n).prodMk (hK n))
  have hProj n : (U n).map Prod.fst = observationLaw (μ n) (hg n) :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_map measurable_fst ((hg n).prodMk (hK n)))
  have hGeo : Tendsto (fun n ↦ (U n).map Prod.fst) atTop (𝓝 P) := hGeom.congr fun n ↦ (hProj n).symm
  have hSupport n : ∀ᵐ p ∂(U n : Measure (X × GaussianCovarianceCone (I × Fin 2))), p.2 ∈ K := by
    apply (ae_map_iff ((hg n).prodMk (hK n)).aemeasurable (measurable_snd hCompact.isClosed.measurableSet)).mpr
    filter_upwards [hNorm n] with x hx
    intro p q
    change |complexProjectionRealCovariance (1 / 2) (a n x) p q| ≤ |(1 / 2 : ℝ)|
    simpa [abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))] using abs_complexProjectionRealCovariance_le (1 / 2) hx p q
  obtain ⟨t, Q, ht, hQ, hWeak⟩ := exists_probabilityMeasure_prod_subsequence_of_compact_snd U P hGeo K hCompact hSupport
  refine ⟨t, Q, ht, hQ, ?_, hWeak⟩
  exact ae_mem_closed_of_tendsto_probabilityMeasure (hCompact.isClosed.preimage continuous_snd) hWeak
    (fun n ↦ hSupport (t n))

end NHBandPoisson
