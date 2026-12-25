module

public import NHBandPoisson.OrderedGaussianProjectionRowsLaw
public import NHBandPoisson.UnitComplexGramMarginal
public import NHBandPoisson.UnitExponentialMoments

/-! Each eigenline's full row sequence has iid standard exponential
marginals, independent of the geometry, for every unit-diagonal Gram law. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

set_option maxHeartbeats 4700000 in
theorem map_orderedSquaredGaussianProjectionRowsWithGeometryLaw_eigenline
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2)))
    (hQ : ∀ᵐ q ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), q.2 ∈ unitGramCovariances I)
    (j : I) :
    (orderedSquaredGaussianProjectionRowsWithGeometryLaw Q : Measure (X × (ℕ → I → ℝ))).map
      (fun p ↦ (p.1, fun r ↦ p.2 r j)) =
      ((Q : Measure (X × GaussianCovarianceCone (I × Fin 2))).map Prod.fst).prod
        (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)) := by
  let A := X × GaussianCovarianceCone (I × Fin 2)
  let V := EuclideanSpace ℝ (I × Fin 2)
  let μ : Measure A := Q
  let ν := Measure.infinitePi (fun _ : ℕ ↦ stdGaussian V)
  let κ := Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)
  let F := orderedSquaredGaussianProjectionRowsReadout (X := X) (I := I)
  let S (p : X × (ℕ → I → ℝ)) := (p.1, fun r ↦ p.2 r j)
  let R (p : A × (ℕ → V)) (r : ℕ) := (F p).2 r j
  have hF : Measurable F := continuous_orderedSquaredGaussianProjectionRowsReadout.measurable
  have hR : Measurable R := measurable_pi_iff.mpr fun r ↦
    (measurable_pi_apply j).comp ((measurable_pi_apply r).comp (measurable_snd.comp hF))
  have hS : Measurable S := measurable_fst.prodMk
    (measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply j).comp ((measurable_pi_apply r).comp measurable_snd))
  have hFibre : ∀ᵐ q ∂μ, ν.map (fun z ↦ R (q, z)) = κ.map (fun x : ℕ → ℝ ↦ x) := by
    filter_upwards [hQ] with q hq
    let T (z : V) := squaredComplexEuclideanCoordinates (sampleGaussianAtCovariance (q.2, z)) j
    have hT : Measurable T := ((continuous_apply j).comp (continuous_squaredComplexEuclideanCoordinates.comp
      (continuous_sampleGaussianAtCovariance.comp (continuous_const.prodMk continuous_id)))).measurable
    change (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian V)).map (fun z : ℕ → V ↦ fun r ↦ T (z r)) =
      (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map id
    rw [Measure.map_id, Measure.infinitePi_map_pi _ (fun _ ↦ hT)]
    exact congrArg Measure.infinitePi (funext fun _ ↦ map_stdGaussian_squaredComplexCoordinate_eq_exponential q.2 hq j)
  change ((μ.prod ν).map F).map S = (μ.map Prod.fst).prod κ
  rw [Measure.map_map hS hF]
  have hProd : (μ.prod κ).map (Prod.map Prod.fst id) = (μ.map Prod.fst).prod κ := by
    rw [← Measure.map_prod_map μ κ measurable_fst measurable_id, Measure.map_id]
  rw [← hProd]
  exact map_prod_of_matching_fibre_laws μ ν κ measurable_fst hR measurable_snd hFibre

theorem ae_orderedSquaredGaussianProjectionRowsWithGeometryLaw_coordinate_ne
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2)))
    (hQ : ∀ᵐ q ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), q.2 ∈ unitGramCovariances I)
    (r : ℕ) (j : I) (b : ℝ) :
    ∀ᵐ p ∂(orderedSquaredGaussianProjectionRowsWithGeometryLaw Q : Measure (X × (ℕ → I → ℝ))),
      p.2 r j ≠ b := by
  let K := orderedSquaredGaussianProjectionRowsWithGeometryLaw Q
  let S (p : X × (ℕ → I → ℝ)) := (p.1, fun r ↦ p.2 r j)
  let κ := Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)
  let μ := (Q : Measure (X × GaussianCovarianceCone (I × Fin 2))).map Prod.fst
  have hS : Measurable S := measurable_fst.prodMk
    (measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply j).comp ((measurable_pi_apply r).comp measurable_snd))
  have hSM : (K : Measure (X × (ℕ → I → ℝ))).map S = μ.prod κ :=
    map_orderedSquaredGaussianProjectionRowsWithGeometryLaw_eigenline Q hQ j
  have hExp : ∀ᵐ x ∂expMeasure 1, x ≠ b := by
    have hVol : ∀ᵐ x : ℝ ∂volume, x ≠ b := by rw [ae_iff]; simp
    exact (withDensity_absolutelyContinuous _ _).ae_le hVol
  have hRead : MeasurePreserving (fun p : X × (ℕ → ℝ) ↦ p.2 r) (μ.prod κ) (expMeasure 1) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) r).comp
      (measurePreserving_snd (μ := μ) (ν := κ))
  rw [← hSM] at hRead
  exact (hRead.comp ⟨hS, rfl⟩).quasiMeasurePreserving.ae hExp

end NHBandPoisson
