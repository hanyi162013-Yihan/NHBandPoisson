module

public import NHBandPoisson.GaussianLawFromCoordinateMoments
public import NHBandPoisson.QuadraticRingBridgePathLimit
public import NHBandPoisson.PoissonSwitchBridgeMarginals
public import NHBandPoisson.PoissonSwitchVariancePositive

/-! Two constructions of the Brownian bridge agree after matching
their variance rates. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

open PlanarPoissonSample

/-- The ratio of the ring bridge standard deviation to that of the switch bridge. -/
def quadraticRingBridgeScale (q : ℝ) : ℝ :=
  Real.sqrt (1/((2*(1-q)/3)*poissonSwitchVarianceRate))

theorem quadraticRingBridgeScale_pos {q : ℝ} (hq : q < 1) :
    0 < quadraticRingBridgeScale q := by
  unfold quadraticRingBridgeScale
  positivity [sub_pos.mpr hq,poissonSwitchVarianceRate_pos]

theorem sq_quadraticRingBridgeScale_mul_varianceRate {q : ℝ} (hq : q < 1) :
    (quadraticRingBridgeScale q)^2*poissonSwitchVarianceRate = 1/(2*(1-q)/3) := by
  have hA : 0 < 2*(1-q)/3 := by positivity [sub_pos.mpr hq]
  unfold quadraticRingBridgeScale
  rw [Real.sq_sqrt (by positivity [poissonSwitchVarianceRate_pos])]
  field_simp [hA.ne',poissonSwitchVarianceRate_pos.ne']

set_option maxHeartbeats 6100000 in
theorem quadraticRingBrownianBridgePathLaw_eq_scaled_switchBridge {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    quadraticRingBrownianBridgePathLaw q hq hq' =
      poissonSwitchBrownianBridgePathLaw.map (fun f ↦ quadraticRingBridgeScale q • f) := by
  let c := quadraticRingBridgeScale q
  let S (f : C(unitInterval, ℝ)) := c • f
  have hS : Measurable S := (continuous_id.const_smul c).measurable
  have hC : c^2*poissonSwitchVarianceRate = 1/(2*(1-q)/3) :=
    sq_quadraticRingBridgeScale_mul_varianceRate hq'
  apply probabilityMeasure_eq_of_unitDyadicPathEval
  intro m
  let I := Fin (2^m+1)
  let t := unitDyadicGrid m
  let E := unitDyadicPathEval m
  let Q := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let ν : Measure (I → ℝ) := Q.map E
  let D : (I → ℝ) →L[ℝ] EuclideanSpace ℝ I :=
    c • (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).symm.toContinuousLinearMap
  let η := ν.map D
  let K : Matrix I I ℝ := Matrix.of fun i j ↦
    unitIntervalBridgeCovarianceKernel (t i:ℝ) (t j:ℝ)/(2*(1-q)/3)
  have hE : Measurable E := (continuous_unitDyadicPathEval m).measurable
  have hD : Measurable D := D.continuous.measurable
  have hOf : Measurable (fun x : EuclideanSpace ℝ I ↦ x.ofLp) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).continuous.measurable
  obtain ⟨hGaussian,hMean,hCov⟩ := poissonSwitchBrownianBridgePathLaw_gaussian_marginal t
    (monotone_unitDyadicGrid m) (unitDyadicGrid_zero m) (unitDyadicGrid_last m)
  let _ : IsGaussian ν := hGaussian
  let _ : IsGaussian η := ((IsGaussian.hasGaussianLaw_id (μ:=ν)).map D).isGaussian_map
  have hRead (x : I → ℝ) (i : I) : D x i = c*x i := rfl
  have hEval (i : I) : Continuous (fun x : EuclideanSpace ℝ I ↦ x i) := by
    let T : EuclideanSpace ℝ I →L[ℝ] ℝ := PiLp.proj 2 (fun _ : I ↦ ℝ) i
    exact T.continuous
  have hEta : η = multivariateGaussian 0 K := by
    apply gaussianLaw_eq_multivariateGaussian_of_coordinates
    · intro i
      rw [show η = ν.map D from rfl,integral_map hD.aemeasurable (hEval i).measurable.aestronglyMeasurable]
      simp_rw [hRead,integral_const_mul]
      change c*(∫ x, x i ∂ν) = 0
      rw [show (∫ x, x i ∂ν) = 0 from hMean i,mul_zero]
    · intro i j
      rw [show η = ν.map D from rfl,covariance_map_fun (hEval i).measurable.aestronglyMeasurable
        (hEval j).measurable.aestronglyMeasurable hD.aemeasurable]
      simp_rw [hRead,covariance_const_mul_left,covariance_const_mul_right]
      rw [show cov[fun x ↦ x i,fun x ↦ x j;ν] =
        poissonSwitchVarianceRate*unitIntervalBridgeCovarianceKernel (t i:ℝ) (t j:ℝ) from hCov i j]
      change c*(c*(poissonSwitchVarianceRate*unitIntervalBridgeCovarianceKernel (t i:ℝ) (t j:ℝ))) =
        unitIntervalBridgeCovarianceKernel (t i:ℝ) (t j:ℝ)/(2*(1-q)/3)
      rw [show ∀ x : ℝ, c*(c*(poissonSwitchVarianceRate*x)) = (c^2*poissonSwitchVarianceRate)*x by
        intro x; ring,hC]
      ring
  change (quadraticRingBrownianBridgePathLaw q hq hq').map E =
    (poissonSwitchBrownianBridgePathLaw.map S).map E
  rw [show E = (fun f i ↦ f (t i)) from rfl,
    quadraticRingBrownianBridgePathLaw_marginals q hq hq' (2^m) t]
  apply ProbabilityMeasure.toMeasure_injective
  change (multivariateGaussian (0 : EuclideanSpace ℝ I) K).map (fun x ↦ x.ofLp) = (Q.map S).map E
  rw [← hEta,show η = (Q.map E).map D from rfl,Measure.map_map hOf hD,
    Measure.map_map (hOf.comp hD) hE,Measure.map_map hE hS]
  rfl

end NHBandPoisson
