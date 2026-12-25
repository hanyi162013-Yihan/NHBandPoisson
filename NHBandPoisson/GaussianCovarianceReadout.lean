module

public import NHBandPoisson.WeightedSphericalPowerMomentLimit
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! A continuous standard Gaussian readout realizes any positive
semidefinite covariance, including singular and random covariances. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev GaussianCovarianceCone (I : Type*) :=
  {A : Matrix I I ℝ // A.PosSemidef}

def sampleGaussianAtCovariance (p : GaussianCovarianceCone I × EuclideanSpace ℝ I) :
    EuclideanSpace ℝ I :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt p.1.val) p.2

set_option maxHeartbeats 1500000 in
theorem continuous_sampleGaussianAtCovariance :
    Continuous (sampleGaussianAtCovariance (I := I)) := by
  have hS : Continuous (fun K : GaussianCovarianceCone I ↦ CFC.sqrt K.val) :=
    CFC.continuousOn_sqrt.comp_continuous continuous_subtype_val (fun K ↦ by
      change (0 : Matrix I I ℝ) ≤ K.val
      exact K.property.nonneg)
  let V := EuclideanSpace ℝ I
  have hM : Continuous (fun p : Matrix I I ℝ × V ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) p.1 p.2) :=
    Matrix.continuous_uncurry_toEuclideanCLM
  have hP : Continuous (fun p : GaussianCovarianceCone I × V ↦ (CFC.sqrt p.1.val, p.2)) :=
    (hS.comp continuous_fst).prodMk continuous_snd
  have h := hM.comp hP
  unfold sampleGaussianAtCovariance
  simpa only [Function.comp_def] using h

theorem map_stdGaussian_sampleGaussianAtCovariance (K : GaussianCovarianceCone I) :
    (stdGaussian (EuclideanSpace ℝ I)).map (fun x ↦ sampleGaussianAtCovariance (K, x)) =
      multivariateGaussian (0 : EuclideanSpace ℝ I) K.val := by
  unfold multivariateGaussian
  simp only [zero_add, sampleGaussianAtCovariance]

def gaussianCovarianceReadout {X : Type*}
    (p : (X × GaussianCovarianceCone I) × EuclideanSpace ℝ I) : X × EuclideanSpace ℝ I :=
  (p.1.1, sampleGaussianAtCovariance (p.1.2, p.2))

theorem continuous_gaussianCovarianceReadout {X : Type*} [TopologicalSpace X] :
    Continuous (gaussianCovarianceReadout (X := X) (I := I)) :=
  (continuous_fst.comp continuous_fst).prodMk
    (continuous_sampleGaussianAtCovariance.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

def gaussianCovarianceMarkedLaw {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    (P : ProbabilityMeasure (X × GaussianCovarianceCone I)) : ProbabilityMeasure (X × EuclideanSpace ℝ I) :=
  (P.prod (⟨stdGaussian (EuclideanSpace ℝ I), inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ I))).map
    gaussianCovarianceReadout

theorem continuous_gaussianCovarianceMarkedLaw {X : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] :
    Continuous (gaussianCovarianceMarkedLaw (X := X) (I := I)) :=
  (ProbabilityMeasure.continuous_map continuous_gaussianCovarianceReadout).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_const))

end NHBandPoisson
