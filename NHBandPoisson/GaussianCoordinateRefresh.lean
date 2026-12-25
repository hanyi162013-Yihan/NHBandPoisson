module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Removing the Gaussian regression on one scalar coordinate makes
the residual independent of that coordinate. A fresh copy of the scalar
can therefore be inserted without changing the law. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace NHBandPoisson

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

theorem integrable_gaussian_coordinate_smul_id (μ : Measure X) [IsGaussian μ]
    (E : X →L[ℝ] ℝ) : Integrable (fun x ↦ E x • x) μ := by
  have hE := ((IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun E).memLp_two
  have hX := IsGaussian.memLp_id μ (2 : ℝ≥0∞) (by simp)
  exact (memLp_one_iff_integrable.mp (hE.smul hX (r := 1)))

def gaussianCoordinateRegressionDirection (μ : Measure X) (E : X →L[ℝ] ℝ) : X :=
  (variance (fun x ↦ E x) μ)⁻¹ • ∫ x, E x • x ∂μ

theorem map_gaussianCoordinateRegressionDirection (μ : Measure X) [IsGaussian μ]
    (E B : X →L[ℝ] ℝ) :
    B (gaussianCoordinateRegressionDirection μ E) =
      (∫ x, E x*B x ∂μ)/(variance (fun x ↦ E x) μ) := by
  rw [gaussianCoordinateRegressionDirection,map_smul,← B.integral_comp_comm
    (integrable_gaussian_coordinate_smul_id μ E)]
  simp only [map_smul,smul_eq_mul,div_eq_inv_mul]

def gaussianScalarCoordinateResidual (μ : Measure X) (E : X →L[ℝ] ℝ) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X -
    (ContinuousLinearMap.toSpanSingleton ℝ (gaussianCoordinateRegressionDirection μ E)).comp E

omit [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem gaussianScalarCoordinateResidual_apply (μ : Measure X) (E : X →L[ℝ] ℝ) (x : X) :
    gaussianScalarCoordinateResidual μ E x = x-E x • gaussianCoordinateRegressionDirection μ E := rfl

theorem gaussianScalarCoordinateResidual_indep (μ : Measure X) [IsGaussian μ] (E : X →L[ℝ] ℝ)
    (hE : (∫ x, E x ∂μ) = 0) (hV : 0 < variance (fun x ↦ E x) μ) :
    IndepFun (gaussianScalarCoordinateResidual μ E) E μ := by
  let g := gaussianCoordinateRegressionDirection μ E
  let D := gaussianScalarCoordinateResidual μ E
  let J := D.prod E
  have hJ : HasGaussianLaw (fun x ↦ (D x,E x)) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun J
  apply hJ.indepFun_of_covariance_strongDual
  intro A B
  have hB (x : ℝ) : B x = x*B 1 := by
    calc
      B x = B (x • (1:ℝ)) := by rw [smul_eq_mul,mul_one]
      _ = _ := by rw [map_smul,smul_eq_mul]
  change covariance (fun x ↦ A (D x)) (fun x ↦ B (E x)) μ = 0
  have hB' : (fun x ↦ B (E x)) = (fun x ↦ E x*B 1) := funext fun x ↦ hB (E x)
  rw [hB',covariance_mul_const_right]
  suffices h : covariance (fun x ↦ A (D x)) (fun x ↦ E x) μ = 0 by rw [h,zero_mul]
  have hm (H : X →L[ℝ] ℝ) : MemLp (fun x ↦ H x) 2 μ :=
    ((IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun H).memLp_two
  have hEg : A g = (∫ x, E x*A x ∂μ)/(variance (fun x ↦ E x) μ) :=
    map_gaussianCoordinateRegressionDirection μ E A
  have hAD : MemLp (fun x ↦ A (D x)) 2 μ := hm (A.comp D)
  rw [covariance_eq_sub hAD (hm E),hE,mul_zero,sub_zero]
  have hF (x : X) : A (D x)*E x = E x*A x-(A g)*(E x*E x) := by
    rw [gaussianScalarCoordinateResidual_apply,map_sub,map_smul,smul_eq_mul]
    change (A x-E x*A g)*E x = _
    ring
  simp_rw [Pi.mul_apply,hF]
  have hI₁ : Integrable (fun x ↦ E x*A x) μ := (hm E).integrable_mul (hm A)
  have hI₂ : Integrable (fun x ↦ E x*E x) μ := (hm E).integrable_mul (hm E)
  rw [integral_sub hI₁ (hI₂.const_mul _),integral_const_mul,hEg]
  have hVar : variance (fun x ↦ E x) μ = ∫ x, E x*E x ∂μ := by
    rw [← covariance_self E.continuous.measurable.aemeasurable,covariance_eq_sub (hm E) (hm E),
      hE,mul_zero,sub_zero]
    rfl
  rw [← hVar]
  field_simp [hV.ne']
  ring

theorem map_gaussianCoordinateRefresh (μ : Measure X) [IsGaussian μ] (E : X →L[ℝ] ℝ)
    (hE : (∫ x, E x ∂μ) = 0) (hV : 0 < variance (fun x ↦ E x) μ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {Z : ℝ → ℝ} (hZ : Measurable Z)
    (hMap : ν.map Z = μ.map E) :
    (μ.prod ν).map (fun p : X × ℝ ↦
      gaussianScalarCoordinateResidual μ E p.1 + Z p.2 • gaussianCoordinateRegressionDirection μ E) = μ := by
  let D := gaussianScalarCoordinateResidual μ E
  let g := gaussianCoordinateRegressionDirection μ E
  let S (p : X × ℝ) := p.1+p.2 • g
  have hS : Measurable S := (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
  have hD : Measurable D := D.continuous.measurable
  have hM := (gaussianScalarCoordinateResidual_indep μ E hE hV).map_prod_eq_prod_map_map
    hD.aemeasurable E.continuous.measurable.aemeasurable
  calc
    _ = ((μ.prod ν).map (Prod.map D Z)).map S := by
      rw [Measure.map_map hS (hD.prodMap hZ)]
      rfl
    _ = ((μ.map D).prod (μ.map E)).map S := by rw [← Measure.map_prod_map μ ν hD hZ,hMap]
    _ = (μ.map (fun x ↦ (D x,E x))).map S := by rw [hM]
    _ = μ := by
      rw [Measure.map_map hS (hD.prodMk E.continuous.measurable)]
      have he : S ∘ (fun x ↦ (D x,E x)) = id := by
        funext x
        change D x+E x • g = x
        rw [gaussianScalarCoordinateResidual_apply,sub_add_cancel]
      rw [he,Measure.map_id]

end NHBandPoisson
