module

public import NHBandPoisson.ComplexGramProjectionRowsLaplace
public import NHBandPoisson.WeakConvergenceOrderedPrefixes
public import Mathlib.Probability.ProductMeasure

/-! Countably many independent squared Gaussian rows share one
geometry-dependent finite covariance. Its prefixes give the finite row laws. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

def orderedSquaredGaussianProjectionRowsReadout
    (p : (X × GaussianCovarianceCone (I × Fin 2)) × (ℕ → EuclideanSpace ℝ (I × Fin 2))) :
    X × (ℕ → I → ℝ) :=
  (p.1.1, fun r ↦ squaredComplexEuclideanCoordinates (sampleGaussianAtCovariance (p.1.2, p.2 r)))

theorem continuous_orderedSquaredGaussianProjectionRowsReadout :
    Continuous (orderedSquaredGaussianProjectionRowsReadout (X := X) (I := I)) :=
  (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun r ↦
    continuous_squaredComplexEuclideanCoordinates.comp (continuous_sampleGaussianAtCovariance.comp
      ((continuous_snd.comp continuous_fst).prodMk ((continuous_apply r).comp continuous_snd))))

def orderedSquaredGaussianProjectionRowsWithGeometryLaw
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))) :
    ProbabilityMeasure (X × (ℕ → I → ℝ)) :=
  observationLaw ((Q : Measure (X × GaussianCovarianceCone (I × Fin 2))).prod
    (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (I × Fin 2)))))
    continuous_orderedSquaredGaussianProjectionRowsReadout.measurable

set_option maxHeartbeats 5200000 in
theorem map_orderedSquaredGaussianProjectionRowsWithGeometryLaw_prefix
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))) (m : ℕ) :
    (orderedSquaredGaussianProjectionRowsWithGeometryLaw Q).map (readOrderedPrefix m) =
      squaredGaussianProjectionRowsWithGeometryLaw (R := Fin m) Q := by
  let V := EuclideanSpace ℝ (I × Fin 2)
  let Y := X × GaussianCovarianceCone (I × Fin 2)
  let μ : Measure Y := Q
  let ν := Measure.infinitePi (fun _ : ℕ ↦ stdGaussian V)
  let κ := Measure.pi (fun _ : Fin m ↦ stdGaussian V)
  let F := orderedSquaredGaussianProjectionRowsReadout (X := X) (I := I)
  let G : Y × (Fin m → V) → X × (Fin m → I → ℝ) :=
    squaredGaussianProjectionRowsReadout (X := X) (I := I) (R := Fin m)
  let R (v : ℕ → V) (j : Fin m) := v j.val
  let P : X × (ℕ → I → ℝ) → X × (Fin m → I → ℝ) := readOrderedPrefix m
  have hP : Measurable P := (continuous_readOrderedPrefix m).measurable
  have hR : Measurable R := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val
  have hRMap : ν.map R = κ := by
    change (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian V)).map (fun x (j : Fin m) ↦ x j.val) = _
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  have hFG : P ∘ F = G ∘ Prod.map id R := by
    funext p
    refine Prod.ext rfl ?_
    change (fun r : Fin m ↦ squaredComplexEuclideanCoordinates (sampleGaussianAtCovariance (p.1.2, p.2 r.val))) =
      squaredProjectionRows (fun r : Fin m ↦ complexValuesOfEuclidean (sampleGaussianAtCovariance (p.1.2, p.2 r.val)))
    exact (squaredProjectionRows_complexValuesOfEuclidean _).symm
  have hGC : Continuous G := continuous_squaredGaussianProjectionRowsReadout
  have hG : Measurable G := hGC.measurable
  apply ProbabilityMeasure.toMeasure_injective
  change ((μ.prod ν).map F).map P = (μ.prod κ).map G
  rw [Measure.map_map hP continuous_orderedSquaredGaussianProjectionRowsReadout.measurable, hFG]
  have hMap : (μ.prod ν).map (Prod.map id R) = μ.prod κ := by
    rw [← Measure.map_prod_map μ ν measurable_id hR, Measure.map_id, hRMap]
  exact (Measure.map_map hG (measurable_id.prodMap hR)).symm.trans (congrArg (Measure.map G) hMap)

end NHBandPoisson
