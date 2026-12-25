module

public import NHBandPoisson.GaussianLawFromCoordinateMoments
public import NHBandPoisson.UnitDyadicPathLaw
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! Evaluation means and covariances determine a Gaussian path law.
Vanishing cross covariances also give independence of two such paths. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology Matrix

namespace NHBandPoisson

theorem indepFun_gaussian_unitIntervalPaths_of_covariance_eval_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] (μ : Measure X) [IsGaussian μ]
    (A B : X →L[ℝ] C(unitInterval, ℝ))
    (h : ∀ s t : unitInterval, cov[fun x ↦ A x s,fun x ↦ B x t;μ] = 0) :
    IndepFun A B μ := by
  let U (s : unitInterval) (x : X) := A x s
  let V (t : unitInterval) (x : X) := B x t
  have hG : IsGaussianProcess (Sum.elim U V) μ := by
    constructor
    intro I
    let H (i : unitInterval ⊕ unitInterval) : X →L[ℝ] ℝ :=
      Sum.elim (fun s ↦ (ContinuousMap.evalCLM ℝ s).comp A)
        (fun t ↦ (ContinuousMap.evalCLM ℝ t).comp B) i
    let T : X →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun i ↦ H i
    have hT : HasGaussianLaw (fun x ↦ T x) μ := (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun T
    apply hT.congr
    exact ae_of_all _ fun x ↦ funext fun ⟨i,_⟩ ↦ by cases i <;> rfl
  have hI := hG.indepFun_of_covariance_eq_zero
    (fun s ↦ ((continuous_eval_const s).comp A.continuous).measurable.aemeasurable)
    (fun t ↦ ((continuous_eval_const t).comp B.continuous).measurable.aemeasurable) h
  have hMap (D : X → C(unitInterval, ℝ)) :
      (inferInstance : MeasurableSpace C(unitInterval, ℝ)).comap D =
        (inferInstance : MeasurableSpace (unitInterval → ℝ)).comap (fun x t ↦ D x t) := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp,Function.comp_def]
  unfold IndepFun Kernel.IndepFun at hI ⊢
  rw [hMap A,hMap B]
  exact hI

theorem probabilityMeasure_unitInterval_gaussian_eq_of_covariances
    (P Q : ProbabilityMeasure C(unitInterval, ℝ))
    [IsGaussian (P : Measure C(unitInterval, ℝ))] [IsGaussian (Q : Measure C(unitInterval, ℝ))]
    (hP : ∀ t : unitInterval, (∫ f, f t ∂(P : Measure C(unitInterval, ℝ))) = 0)
    (hQ : ∀ t : unitInterval, (∫ f, f t ∂(Q : Measure C(unitInterval, ℝ))) = 0)
    (hCov : ∀ s t : unitInterval,
      cov[fun f ↦ f s,fun f ↦ f t;(P : Measure C(unitInterval, ℝ))] =
        cov[fun f ↦ f s,fun f ↦ f t;(Q : Measure C(unitInterval, ℝ))]) :
    P = Q := by
  apply probabilityMeasure_eq_of_unitDyadicPathEval
  intro m
  let I := Fin (2^m+1)
  let t := unitDyadicGrid m
  let J : C(unitInterval, ℝ) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi (fun i ↦ ContinuousMap.evalCLM ℝ (t i))
  let D : C(unitInterval, ℝ) →L[ℝ] EuclideanSpace ℝ I :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).symm.toContinuousLinearMap.comp J
  let K : Matrix I I ℝ := Matrix.of fun i j ↦
    cov[fun f ↦ f (t i),fun f ↦ f (t j);(Q : Measure C(unitInterval, ℝ))]
  have hEval (i : I) : Continuous (fun x : EuclideanSpace ℝ I ↦ x i) :=
    (PiLp.proj 2 (fun _ : I ↦ ℝ) i : EuclideanSpace ℝ I →L[ℝ] ℝ).continuous
  have hIdent (R : ProbabilityMeasure C(unitInterval, ℝ)) [IsGaussian (R : Measure C(unitInterval, ℝ))]
      (hMean : ∀ u : unitInterval, (∫ f, f u ∂(R : Measure C(unitInterval, ℝ))) = 0)
      (hR : ∀ i j : I, cov[fun f ↦ f (t i),fun f ↦ f (t j);(R : Measure C(unitInterval, ℝ))] = K i j) :
      (R : Measure C(unitInterval, ℝ)).map D = multivariateGaussian 0 K := by
    let μ := (R : Measure C(unitInterval, ℝ))
    let _ : IsGaussian (μ.map D) := ((IsGaussian.hasGaussianLaw_id (μ := μ)).map D).isGaussian_map
    apply gaussianLaw_eq_multivariateGaussian_of_coordinates
    · intro i
      rw [integral_map D.continuous.measurable.aemeasurable (hEval i).measurable.aestronglyMeasurable]
      exact hMean (t i)
    · intro i j
      rw [covariance_map_fun (hEval i).measurable.aestronglyMeasurable
        (hEval j).measurable.aestronglyMeasurable D.continuous.measurable.aemeasurable]
      exact hR i j
  have hD' (R : ProbabilityMeasure C(unitInterval, ℝ)) :
      (R : Measure C(unitInterval, ℝ)).map (unitDyadicPathEval m) =
        ((R : Measure C(unitInterval, ℝ)).map D).map (fun x ↦ x.ofLp) := by
    have hOf : Measurable (fun x : EuclideanSpace ℝ I ↦ x.ofLp) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).continuous.measurable
    rw [Measure.map_map hOf D.continuous.measurable]
    rfl
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map,hD']
  rw [hIdent P hP (fun i j ↦ hCov (t i) (t j)),hIdent Q hQ (fun _ _ ↦ rfl)]

end NHBandPoisson
