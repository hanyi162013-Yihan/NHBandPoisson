module

public import NHBandPoisson.CriticalRingLocalBrownianLaw
public import NHBandPoisson.CriticalRingWindowMesoscopicBrownianVector

/-! The centered local Brownian law has the same Euclidean evaluation
laws as the finite Gaussian limits for the mesoscopic log path. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ProbabilityTheory Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

variable {ι : Type*} [Fintype ι]

def ringPathEuclideanEval (t : ι → unitInterval) : Path →L[ℝ] EuclideanSpace ℝ ι where
  toFun f := WithLp.toLp 2 (fun i ↦ f (t i))
  map_add' f g := by ext i; rfl
  map_smul' c f := by ext i; rfl
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_eval_const (t i))

omit [Fintype ι] in
theorem ringPathEuclideanEval_apply (t : ι → unitInterval) (f : Path) (i : ι) :
    ringPathEuclideanEval t f i = f (t i) := rfl

set_option maxHeartbeats 10800000 in
theorem criticalRingLocalBrownianLaw_map_euclideanEval [DecidableEq ι]
    (t : ι → unitInterval) (hS : (mesoscopicBrownianCovariance (fun i ↦ (t i:ℝ))).PosSemidef) :
    criticalRingLocalBrownianLaw.map (ringPathEuclideanEval t) =
      centeredMultivariateGaussianProbability (mesoscopicBrownianCovariance (fun i ↦ (t i:ℝ))) := by
  let E := EuclideanSpace ℝ ι
  let μ := (criticalRingLocalBrownianLaw : Measure Path)
  let A := ringPathEuclideanEval t
  let S := mesoscopicBrownianCovariance (fun i ↦ (t i:ℝ))
  let _ : IsGaussian μ := isGaussian_criticalRingLocalBrownianLaw
  apply ProbabilityMeasure.toMeasure_injective
  change μ.map A = multivariateGaussian (0:E) S
  apply IsGaussian.ext
  · simp only [id_eq,integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map]
    swap
    · exact IsGaussian.integrable_id
    ext i
    change (∫ f, f ∂μ) (t i) = 0
    let D : Path →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (t i)
    have hI := D.integral_comp_comm (φ := (id : Path → Path)) (IsGaussian.integrable_id (μ := μ))
    change (∫ f, f (t i) ∂μ) = (∫ f, f ∂μ) (t i) at hI
    rw [← hI]
    exact integral_criticalRingLocalBrownianLaw_eval_zero (t i)
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i j ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply,ContinuousLinearMap.toBilinForm_apply,
    covarianceBilin_apply_eq_cov,covariance_map]
  · have hInner (a : ι) : (fun x : E ↦ ⟪(EuclideanSpace.basisFun ι ℝ).toBasis a,x⟫_ℝ) =
        fun x ↦ x a := by ext; simp [PiLp.inner_apply]
    have hEval (a : ι) :
        (fun x ↦ ⟪(EuclideanSpace.basisFun ι ℝ).toBasis a,x⟫_ℝ) ∘ A = fun f ↦ f (t a) := by
      rw [hInner]
      rfl
    rw [hEval i,hEval j,covarianceBilin_multivariateGaussian hS]
    change cov[fun f ↦ f (t i),fun f ↦ f (t j);(criticalRingLocalBrownianLaw : Measure Path)] = _
    rw [covariance_criticalRingLocalBrownianLaw_eval]
    simp [mesoscopicBrownianCovariance]
  any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
  · exact A.continuous.measurable.aemeasurable
  · exact IsGaussian.memLp_two_id (μ := μ.map A)

theorem tendsto_probabilityMeasure_map_euclideanEval_of_tendsto
    {P : ℕ → ProbabilityMeasure Path} {Q : ProbabilityMeasure Path} (hP : Tendsto P atTop (𝓝 Q))
    (T : ℕ → ι → unitInterval) (t : ι → unitInterval)
    (hT : ∀ i, Tendsto (fun n ↦ T n i) atTop (𝓝 (t i))) :
    Tendsto (fun n ↦ (P n).map (ringPathEuclideanEval (T n))) atTop (𝓝 (Q.map (ringPathEuclideanEval t))) := by
  apply tendsto_probabilityMeasure_map_of_varying_readout hP
    (fun n ↦ ringPathEuclideanEval (T n)) (fun n ↦ (ringPathEuclideanEval (T n)).continuous.measurable)
    (ringPathEuclideanEval t) (ringPathEuclideanEval t).continuous
  intro ψ hψ f g hf
  have h : Tendsto (fun n i ↦ f n (T (ψ n) i)) atTop (𝓝 (fun i ↦ g (t i))) :=
    tendsto_pi_nhds.mpr fun i ↦ continuous_eval.continuousAt.tendsto.comp
      (hf.prodMk_nhds ((hT i).comp hψ))
  exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).continuousAt.tendsto.comp h

end NHBandPoisson
