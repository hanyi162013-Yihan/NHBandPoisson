module

public import NHBandPoisson.ComplexProjectionCovarianceCompactness

/-! The realified complex covariance constraint is closed and is
therefore retained by a joint weak limit of projected Gaussian marks. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Matrix Matrix.Norms.L2Operator NNReal Topology ComplexOrder

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def complexGramFromRealCovariance (K : GaussianCovarianceCone (I × Fin 2)) : Matrix I I ℂ :=
  fun j k ↦ Complex.mk (2 * K.val (j, 0) (k, 0)) (2 * K.val (j, 1) (k, 0))

theorem continuous_complexGramFromRealCovariance :
    Continuous (complexGramFromRealCovariance (I := I)) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro k
  have hEntry (p q : I × Fin 2) : Continuous (fun K : GaussianCovarianceCone (I × Fin 2) ↦ K.val p q) :=
    (continuous_apply q).comp ((continuous_apply p).comp continuous_subtype_val)
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (((hEntry (j, 0) (k, 0)).const_mul 2).prodMk ((hEntry (j, 1) (k, 0)).const_mul 2))

theorem complexGramFromRealCovariance_eq_of_realified
    (K : GaussianCovarianceCone (I × Fin 2)) (G : Matrix I I ℂ)
    (hK : K.val = realCovarianceOfComplexGram (1 / 2) G) :
    complexGramFromRealCovariance K = G := by
  ext j k
  apply Complex.ext <;> simp [complexGramFromRealCovariance, hK, realCovarianceOfComplexGram,
    NNReal.coe_div] <;> ring

theorem continuous_realCovarianceOfComplexGram (σ : ℝ≥0) :
    Continuous (realCovarianceOfComplexGram (I := I) σ) := by
  apply continuous_pi
  intro p
  apply continuous_pi
  intro q
  unfold realCovarianceOfComplexGram
  split_ifs <;> fun_prop

theorem posSemidef_complexProjectionGram {J : Type*} [Fintype J] (a : I → J → ℂ) :
    (complexProjectionGram a).PosSemidef := by
  let A : Matrix J I ℂ := fun j i ↦ a i j
  have h : complexProjectionGram a = Aᴴ * A := by
    ext i k
    rfl
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self A

def realifiedComplexCovariances (I : Type*) [Fintype I] [DecidableEq I] :
    Set (GaussianCovarianceCone (I × Fin 2)) :=
  {K | K.val = realCovarianceOfComplexGram (1 / 2) (complexGramFromRealCovariance K) ∧
    (complexGramFromRealCovariance K).PosSemidef}

theorem isClosed_realifiedComplexCovariances :
    IsClosed (realifiedComplexCovariances I) := by
  have hReal : IsClosed {K : GaussianCovarianceCone (I × Fin 2) |
      K.val = realCovarianceOfComplexGram (1 / 2) (complexGramFromRealCovariance K)} :=
    isClosed_eq continuous_subtype_val
      ((continuous_realCovarianceOfComplexGram (1 / 2)).comp continuous_complexGramFromRealCovariance)
  have hPSD : IsClosed {K : GaussianCovarianceCone (I × Fin 2) | (complexGramFromRealCovariance K).PosSemidef} :=
    Matrix.posSemidef_is_closed.preimage continuous_complexGramFromRealCovariance
  exact hReal.inter hPSD

theorem complexProjectionCovarianceCone_mem_realifiedComplexCovariances
    {J : Type*} [Fintype J] (a : I → J → ℂ) :
    complexProjectionCovarianceCone (1 / 2) a ∈ realifiedComplexCovariances I := by
  let K := complexProjectionCovarianceCone (1 / 2) a
  have hK : K.val = realCovarianceOfComplexGram (1 / 2) (complexProjectionGram a) :=
    complexProjectionRealCovariance_eq_complexGram (1 / 2) a
  have hGram : complexGramFromRealCovariance K = complexProjectionGram a :=
    complexGramFromRealCovariance_eq_of_realified K _ hK
  exact ⟨hGram.symm ▸ hK, hGram.symm ▸ posSemidef_complexProjectionGram a⟩

set_option maxHeartbeats 2100000 in
theorem ae_realifiedComplexCovariance_of_projection_weak_limit
    {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {Ω J : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (J n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {g : ∀ n, Ω n → X} (hg : ∀ n, Measurable (g n))
    {a : ∀ n, Ω n → I → J n → ℂ} (ha : ∀ n, Measurable (a n))
    {Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))}
    (hWeak : Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk
      ((continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp (ha n)))) atTop (𝓝 Q)) :
    ∀ᵐ p ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), p.2 ∈ realifiedComplexCovariances I := by
  let : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric X
  let D : Set (X × GaussianCovarianceCone (I × Fin 2)) := Prod.snd ⁻¹' realifiedComplexCovariances I
  have hC : IsClosed D := isClosed_realifiedComplexCovariances.preimage continuous_snd
  apply ae_mem_closed_of_tendsto_probabilityMeasure hC hWeak
  intro n
  apply (ae_map_iff ((hg n).prodMk ((continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
    (ha n))).aemeasurable hC.measurableSet).mpr
  exact ae_of_all _ fun x ↦ complexProjectionCovarianceCone_mem_realifiedComplexCovariances (a n x)

end NHBandPoisson
