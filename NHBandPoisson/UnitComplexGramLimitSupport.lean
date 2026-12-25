module

public import NHBandPoisson.RealifiedComplexCovarianceSupport
public import NHBandPoisson.ComplexProjectionCovarianceCompactness

/-! Unit direction families retain unit diagonal in their reconstructed
complex Gram matrix under weak convergence with arbitrary geometry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Matrix Matrix.Norms.L2Operator Topology ComplexConjugate

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem complexProjectionGram_diagonal_eq_directionLengthSq
    {J : Type*} [Fintype J] (a : I → J → ℂ) (j : I) :
    complexProjectionGram a j j = (directionLengthSq (a j) : ℂ) := by
  rw [complexProjectionGram, directionLengthSq, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm, Complex.mul_conj, Complex.sq_norm]

def unitGramCovariances (I : Type*) [Fintype I] [DecidableEq I] :
    Set (GaussianCovarianceCone (I × Fin 2)) :=
  realifiedComplexCovariances I ∩ {K | ∀ j, complexGramFromRealCovariance K j j = 1}

theorem isClosed_unitGramCovariances : IsClosed (unitGramCovariances I) := by
  apply isClosed_realifiedComplexCovariances.inter
  rw [show {K : GaussianCovarianceCone (I × Fin 2) | ∀ j, complexGramFromRealCovariance K j j = 1} =
    ⋂ j : I, {K | complexGramFromRealCovariance K j j = 1} from Set.setOf_forall (fun j K ↦ complexGramFromRealCovariance K j j = 1)]
  exact isClosed_iInter fun j ↦ isClosed_eq ((continuous_apply j).comp
    ((continuous_apply j).comp continuous_complexGramFromRealCovariance)) continuous_const

theorem complexProjectionCovarianceCone_mem_unitGramCovariances
    {J : Type*} [Fintype J] (a : I → J → ℂ) (hA : ∀ j, directionLengthSq (a j) = 1) :
    complexProjectionCovarianceCone (1 / 2) a ∈ unitGramCovariances I := by
  refine ⟨complexProjectionCovarianceCone_mem_realifiedComplexCovariances a, ?_⟩
  intro j
  have hK : (complexProjectionCovarianceCone (1 / 2) a).val =
      realCovarianceOfComplexGram (1 / 2) (complexProjectionGram a) :=
    complexProjectionRealCovariance_eq_complexGram (1 / 2) a
  rw [complexGramFromRealCovariance_eq_of_realified _ _ hK, complexProjectionGram_diagonal_eq_directionLengthSq,
    hA, Complex.ofReal_one]

set_option maxHeartbeats 2600000 in
theorem ae_unitGramCovariance_of_projection_weak_limit
    {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {Ω J : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (J n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {g : ∀ n, Ω n → X} (hg : ∀ n, Measurable (g n))
    {a : ∀ n, Ω n → I → J n → ℂ} (ha : ∀ n, Measurable (a n))
    (hA : ∀ n, ∀ᵐ x ∂μ n, ∀ j, directionLengthSq (a n x j) = 1)
    {Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))}
    (hWeak : Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk
      ((continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp (ha n)))) atTop (𝓝 Q)) :
    ∀ᵐ q ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), q.2 ∈ unitGramCovariances I := by
  let C : Set (X × GaussianCovarianceCone (I × Fin 2)) := Prod.snd ⁻¹' unitGramCovariances I
  have hC : IsClosed C := isClosed_unitGramCovariances.preimage continuous_snd
  let : PseudoMetricSpace (X × GaussianCovarianceCone (I × Fin 2)) := pseudoMetrizableSpacePseudoMetric _
  apply ae_mem_closed_of_tendsto_probabilityMeasure hC hWeak
  intro n
  let h := (hg n).prodMk ((continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp (ha n))
  apply (ae_map_iff h.aemeasurable hC.measurableSet).mpr
  exact (hA n).mono fun x hx ↦ complexProjectionCovarianceCone_mem_unitGramCovariances (a n x) hx

end NHBandPoisson
