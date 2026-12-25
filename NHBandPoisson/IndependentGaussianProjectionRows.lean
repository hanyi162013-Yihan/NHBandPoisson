module

public import NHBandPoisson.UnitGramOrderedMarginalLaw
public import NHBandPoisson.GaussianProductCovariance

/-! A unit-diagonal Gram law with zero cross-line covariances gives
independent exponential marks across all rows and all selected lines. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def independentUnitExponentialRowLaw (I : Type*) [Fintype I] : Measure (I → ℝ) :=
  Measure.pi (fun _ : I ↦ expMeasure 1)

instance isProbabilityMeasure_independentUnitExponentialRowLaw :
    IsProbabilityMeasure (independentUnitExponentialRowLaw I) := by
  unfold independentUnitExponentialRowLaw
  infer_instance

def independentUnitExponentialRowsLaw (I : Type*) [Fintype I] : Measure (ℕ → I → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ independentUnitExponentialRowLaw I)

instance isProbabilityMeasure_independentUnitExponentialRowsLaw :
    IsProbabilityMeasure (independentUnitExponentialRowsLaw I) := by
  unfold independentUnitExponentialRowsLaw
  infer_instance

set_option maxHeartbeats 6600000 in
theorem map_stdGaussian_squaredComplexCoordinates_eq_product
    (K : GaussianCovarianceCone (I × Fin 2))
    (hUnit : K ∈ unitGramCovariances I)
    (hCross : ∀ j k : I × Fin 2, j.1 ≠ k.1 → K.val j k = 0) :
    (stdGaussian (EuclideanSpace ℝ (I × Fin 2))).map
      (fun z ↦ squaredComplexEuclideanCoordinates (sampleGaussianAtCovariance (K, z))) =
      independentUnitExponentialRowLaw I := by
  let V := EuclideanSpace ℝ (I × Fin 2)
  let R := EuclideanSpace ℝ (Fin 2)
  let block (j : I) : GaussianCovarianceCone (Fin 2) :=
    ⟨K.val.submatrix (Prod.mk j) (Prod.mk j), K.property.submatrix (Prod.mk j)⟩
  have hBlock : K = rankBlockCovariance block := by
    apply Subtype.ext
    ext ⟨j, r⟩ ⟨k, s⟩
    by_cases h : j = k
    · subst k
      simp only [rankBlockCovariance, rankBlockCovarianceMatrix, ite_true, block, Matrix.submatrix_apply]
    · simp only [rankBlockCovariance, rankBlockCovarianceMatrix, ite_eq_right h, hCross (j, r) (k, s) h]
  let A (z : V) := sampleGaussianAtCovariance (K, z)
  let S (z : V) := splitGaussianRanks (G := I) (I := Fin 2) (A z)
  let M (j : I) := multivariateGaussian (0 : R) (block j).val
  let F (x : R) := x 0 ^ 2 + x 1 ^ 2
  have hA : Measurable A := (continuous_sampleGaussianAtCovariance.comp (continuous_const.prodMk continuous_id)).measurable
  have hS : Measurable S := continuous_splitGaussianRanks.measurable.comp hA
  have hF : Measurable F := (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2).add
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).pow 2)).measurable
  have hSplit : (stdGaussian V).map S = Measure.pi M := by
    change (stdGaussian V).map (splitGaussianRanks ∘ A) = _
    rw [← Measure.map_map continuous_splitGaussianRanks.measurable hA, show (stdGaussian V).map A =
      multivariateGaussian (0 : V) K.val from map_stdGaussian_sampleGaussianAtCovariance K]
    rw [hBlock]
    exact (measurePreserving_splitGaussianRanks block).map_eq
  have hMarg (j : I) : (M j).map F = expMeasure 1 := by
    have hEval : MeasurePreserving (fun x : I → R ↦ x j) (Measure.pi M) (M j) :=
      measurePreserving_eval M j
    rw [← hEval.map_eq, ← hSplit, Measure.map_map hEval.measurable hS,
      Measure.map_map hF (hEval.measurable.comp hS)]
    exact map_stdGaussian_squaredComplexCoordinate_eq_exponential K hUnit j
  let T (x : I → R) (j : I) := F (x j)
  have hT : Measurable T := measurable_pi_iff.mpr fun j ↦ hF.comp (measurable_pi_apply j)
  change (stdGaussian V).map (T ∘ S) = _
  let : ∀ j, IsProbabilityMeasure ((M j).map F) := fun j ↦ by
    rw [hMarg j]
    infer_instance
  rw [← Measure.map_map hT hS, hSplit]
  calc
    _ = Measure.pi (fun j ↦ (M j).map F) :=
      Measure.pi_map_pi (μ := M) (f := fun _ ↦ F) (fun _ ↦ hF.aemeasurable)
    _ = _ := congrArg Measure.pi (funext hMarg)

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

set_option maxHeartbeats 5500000 in
theorem orderedSquaredGaussianProjectionRowsWithGeometryLaw_eq_independent_product
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2)))
    (hQ : ∀ᵐ q ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))),
      q.2 ∈ unitGramCovariances I ∧ ∀ j k : I × Fin 2, j.1 ≠ k.1 → q.2.val j k = 0) :
    (orderedSquaredGaussianProjectionRowsWithGeometryLaw Q : Measure (X × (ℕ → I → ℝ))) =
      ((Q : Measure (X × GaussianCovarianceCone (I × Fin 2))).map Prod.fst).prod
        (independentUnitExponentialRowsLaw I) := by
  let A := X × GaussianCovarianceCone (I × Fin 2)
  let V := EuclideanSpace ℝ (I × Fin 2)
  let μ : Measure A := Q
  let ν := Measure.infinitePi (fun _ : ℕ ↦ stdGaussian V)
  let κ := independentUnitExponentialRowsLaw I
  let F := orderedSquaredGaussianProjectionRowsReadout (X := X) (I := I)
  let R (p : A × (ℕ → V)) := (F p).2
  have hR : Measurable R := measurable_snd.comp continuous_orderedSquaredGaussianProjectionRowsReadout.measurable
  have hFibre : ∀ᵐ q ∂μ, ν.map (fun z ↦ R (q, z)) = κ.map (fun x : ℕ → I → ℝ ↦ x) := by
    filter_upwards [hQ] with q hq
    let T (z : V) := squaredComplexEuclideanCoordinates (sampleGaussianAtCovariance (q.2, z))
    have hT : Measurable T := (continuous_squaredComplexEuclideanCoordinates.comp
      (continuous_sampleGaussianAtCovariance.comp (continuous_const.prodMk continuous_id))).measurable
    change (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian V)).map (fun z : ℕ → V ↦ fun r ↦ T (z r)) =
      κ.map id
    rw [Measure.map_id, Measure.infinitePi_map_pi _ (fun _ ↦ hT)]
    exact congrArg Measure.infinitePi (funext fun _ ↦ map_stdGaussian_squaredComplexCoordinates_eq_product q.2 hq.1 hq.2)
  change (μ.prod ν).map F = (μ.map Prod.fst).prod κ
  have hProd : (μ.prod κ).map (Prod.map Prod.fst id) = (μ.map Prod.fst).prod κ := by
    rw [← Measure.map_prod_map μ κ measurable_fst measurable_id, Measure.map_id]
  rw [← hProd]
  exact map_prod_of_matching_fibre_laws μ ν κ measurable_fst hR measurable_snd hFibre

end NHBandPoisson
