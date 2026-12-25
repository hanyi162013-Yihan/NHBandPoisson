module

public import NHBandPoisson.GaussianCovarianceReadout
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! A homogeneous quartic Gaussian expectation varies continuously
with its multilinear coefficients and finite-dimensional covariance. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "V" => EuclideanSpace ℝ I
local notation "Q" => V [×4]→L[ℝ] ℝ

omit [DecidableEq I] in
private theorem gaussianQuartic_le (F : Q) (z : V) :
    ‖F (fun _ ↦ z)‖ ≤ ‖F‖ * ‖z‖ ^ 4 := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using F.le_opNorm (fun _ ↦ z)

omit [DecidableEq I] in
private theorem integrable_stdGaussian_norm_fourth :
    Integrable (fun z : V ↦ ‖z‖ ^ 4) (stdGaussian V) :=
  (IsGaussian.memLp_id (stdGaussian V) 4 (by norm_num)).integrable_norm_pow' (p := 4)

omit [DecidableEq I] in
private theorem integrable_stdGaussian_quartic (F : Q) :
    Integrable (fun z : V ↦ F (fun _ ↦ z)) (stdGaussian V) := by
  have h : Continuous (fun z : V ↦ F (fun _ ↦ z)) :=
    F.cont.comp (continuous_pi fun _ ↦ continuous_id)
  exact (integrable_stdGaussian_norm_fourth.const_mul ‖F‖).mono' h.measurable.aestronglyMeasurable
    (ae_of_all _ (gaussianQuartic_le F))

def stdGaussianQuarticIntegral (I : Type*) [Fintype I] [DecidableEq I] :
    (EuclideanSpace ℝ I [×4]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  let E := EuclideanSpace ℝ I
  let μ := stdGaussian E
  let K := ∫ z : E, ‖z‖ ^ 4 ∂μ
  ({
    toFun := fun F ↦ ∫ z : E, F (fun _ ↦ z) ∂μ
    map_add' := by
      intro F G
      change (∫ z : E, F (fun _ ↦ z) + G (fun _ ↦ z) ∂μ) =
        (∫ z : E, F (fun _ ↦ z) ∂μ) + ∫ z : E, G (fun _ ↦ z) ∂μ
      exact integral_add (integrable_stdGaussian_quartic F) (integrable_stdGaussian_quartic G)
    map_smul' := by
      intro a F
      change (∫ z : E, a * F (fun _ ↦ z) ∂μ) = a * (∫ z : E, F (fun _ ↦ z) ∂μ)
      exact integral_const_mul _ _
  } : (E [×4]→L[ℝ] ℝ) →ₗ[ℝ] ℝ).mkContinuous K (fun F ↦ by
    change ‖∫ z : E, F (fun _ ↦ z) ∂μ‖ ≤ K * ‖F‖
    calc
      _ ≤ ∫ z : E, ‖F (fun _ ↦ z)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ z : E, ‖F‖ * ‖z‖ ^ 4 ∂μ := integral_mono
        (integrable_stdGaussian_quartic F).norm (integrable_stdGaussian_norm_fourth.const_mul ‖F‖)
        (gaussianQuartic_le F)
      _ = _ := by rw [integral_const_mul, mul_comm])

set_option maxHeartbeats 4800000 in
theorem continuous_gaussianQuarticIntegral :
    Continuous (fun p : Q × GaussianCovarianceCone I ↦
      ∫ z : V, p.1 (fun _ ↦ z) ∂multivariateGaussian 0 p.2.val) := by
  let R (K : GaussianCovarianceCone I) : V →L[ℝ] V :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt K.val)
  have hS : Continuous (fun K : GaussianCovarianceCone I ↦ CFC.sqrt K.val) :=
    CFC.continuousOn_sqrt.comp_continuous continuous_subtype_val fun K ↦ K.property.nonneg
  have hR : Continuous R :=
    (Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap
      |>.toContinuousLinearMap.continuous.comp hS
  let compose := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    ℝ (fun _ : Fin 4 ↦ V) (fun _ : Fin 4 ↦ V) ℝ
  have hComp : Continuous (fun p : Q × GaussianCovarianceCone I ↦
      p.1.compContinuousLinearMap (fun _ ↦ R p.2)) :=
    (compose.cont.comp (continuous_pi fun _ ↦ hR.comp continuous_snd)).clm_apply continuous_fst
  have hEq (p : Q × GaussianCovarianceCone I) :
      (∫ z : V, p.1 (fun _ ↦ z) ∂multivariateGaussian 0 p.2.val) =
        stdGaussianQuarticIntegral I (p.1.compContinuousLinearMap (fun _ ↦ R p.2)) := by
    have h := map_stdGaussian_sampleGaussianAtCovariance p.2
    change (stdGaussian V).map (R p.2) = _ at h
    rw [← h]
    let f (z : V) := p.1 (fun _ ↦ z)
    have hf : Continuous f := p.1.cont.comp (continuous_pi fun _ ↦ continuous_id)
    change (∫ z, f z ∂(stdGaussian V).map (R p.2)) = ∫ z, f (R p.2 z) ∂stdGaussian V
    exact integral_map_of_stronglyMeasurable (R p.2).continuous.measurable hf.stronglyMeasurable
  simp_rw [hEq]
  exact (stdGaussianQuarticIntegral I).continuous.comp hComp

end NHBandPoisson
