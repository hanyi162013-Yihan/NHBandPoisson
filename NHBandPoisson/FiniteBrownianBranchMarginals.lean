module

public import NHBandPoisson.MesoscopicBrownianBranchMarginals
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! Evaluations of finitely many independent Brownian paths are jointly
Gaussian, with zero covariance between distinct branches. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix ProbabilityTheory

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

def criticalRingLocalBrownianFamilyLaw (J : Type*) [Fintype J] : ProbabilityMeasure (J → Path) :=
  ProbabilityMeasure.pi (fun _ : J ↦ criticalRingLocalBrownianLaw)

def brownianFamilyOverlap {I J : Type*} [DecidableEq J] (branch : I → J)
    (t : I → unitInterval) : Matrix I I ℝ :=
  fun i j ↦ if branch i = branch j then min (t i:ℝ) (t j:ℝ) else 0

def ringFamilyEuclideanEval {I J : Type*} [Fintype J] (branch : I → J) (t : I → unitInterval) :
    (J → Path) →L[ℝ] EuclideanSpace ℝ I where
  toFun p := WithLp.toLp 2 (fun i ↦ p (branch i) (t i))
  map_add' p q := by ext i; rfl
  map_smul' c p := by ext i; rfl
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    (continuous_eval_const (t i)).comp (continuous_apply (branch i)))

@[simp] theorem ringFamilyEuclideanEval_apply {I J : Type*} [Fintype J] (branch : I → J)
    (t : I → unitInterval) (p : J → Path) (i : I) :
    ringFamilyEuclideanEval branch t p i = p (branch i) (t i) := rfl

theorem criticalRingLocalBrownianFamilyLaw_map_eval {J : Type*} [Fintype J] (j : J) :
    (criticalRingLocalBrownianFamilyLaw J).map (Function.eval j) = criticalRingLocalBrownianLaw :=
  ProbabilityMeasure.toMeasure_injective (measurePreserving_eval (μ :=
    fun _ : J ↦ (criticalRingLocalBrownianLaw : Measure Path)) j).map_eq

set_option maxHeartbeats 10500000 in
theorem map_independentBrownianFamily_euclideanEval {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (branch : I → J) (t : I → unitInterval)
    (hS : ((3/2:ℝ) • brownianFamilyOverlap branch t).PosSemidef) :
    (criticalRingLocalBrownianFamilyLaw J).map (ringFamilyEuclideanEval branch t) =
      centeredMultivariateGaussianProbability ((3/2:ℝ) • brownianFamilyOverlap branch t) := by
  let B := (criticalRingLocalBrownianLaw : Measure Path)
  let μ := Measure.pi (fun _ : J ↦ B)
  let A := ringFamilyEuclideanEval branch t
  let S := (3/2:ℝ) • brownianFamilyOverlap branch t
  let _ : IsGaussian B := isGaussian_criticalRingLocalBrownianLaw
  let E := EuclideanSpace ℝ I
  let U (u : unitInterval) (p : Path) := p u
  have hU (u : unitInterval) : MemLp (U u) 2 B :=
    ((IsGaussian.hasGaussianLaw_id (μ := B)).map_fun (ContinuousMap.evalCLM ℝ u)).memLp_two
  have hObs (j : J) : MeasurePreserving (Function.eval j) μ B := measurePreserving_eval (fun _ : J ↦ B) j
  have hInd : iIndepFun (fun j (p : J → Path) ↦ p j) μ :=
    iIndepFun_pi (X := fun _ : J ↦ id) (fun _ ↦ measurable_id.aemeasurable)
  let _ : IsGaussian μ := by
    have hLaw (j : J) : HasGaussianLaw (Function.eval j) μ := by
      refine ⟨(hObs j).measurable.aemeasurable,?_⟩
      rw [(hObs j).map_eq]
      infer_instance
    have h := (hInd.hasGaussianLaw hLaw).isGaussian_map
    change IsGaussian (μ.map id) at h
    rwa [Measure.map_id] at h
  have hCov (i j : I) :
      cov[U (t i) ∘ Function.eval (branch i),U (t j) ∘ Function.eval (branch j);μ] = S i j := by
    change _ = (3/2)* (if branch i = branch j then min (t i:ℝ) (t j:ℝ) else 0)
    by_cases h : branch i = branch j
    · rw [ite_eq_left h,h]
      have hM (u : unitInterval) : AEStronglyMeasurable (U u) (μ.map (Function.eval (branch j))) :=
        (hObs _).map_eq.symm ▸ (hU u).aestronglyMeasurable
      rw [← covariance_map (hM _) (hM _) (hObs _).measurable.aemeasurable,(hObs _).map_eq]
      exact covariance_criticalRingLocalBrownianLaw_eval _ _
    · rw [ite_eq_right h,mul_zero]
      exact ((hInd.indepFun h).comp (continuous_eval_const _).measurable
        (continuous_eval_const _).measurable).covariance_eq_zero
          ((hU _).comp_measurePreserving (hObs _)) ((hU _).comp_measurePreserving (hObs _))
  apply ProbabilityMeasure.toMeasure_injective
  change μ.map A = multivariateGaussian (0:E) S
  apply IsGaussian.ext
  · simp only [id_eq,integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map (IsGaussian.integrable_id (μ := μ)) A]
    ext i
    let D := (EuclideanSpace.proj (𝕜 := ℝ) i).comp A
    have hI := D.integral_comp_comm (φ := id) (IsGaussian.integrable_id (μ := μ))
    change (∫ p, U (t i) (p (branch i)) ∂μ) = A (∫ p, p ∂μ) i at hI
    change A (∫ p, p ∂μ) i = 0
    rw [← hI]
    change (∫ p, U (t i) (Function.eval (branch i) p) ∂μ) = 0
    rw [← integral_map (hObs (branch i)).measurable.aemeasurable
      (show AEStronglyMeasurable (U (t i)) (μ.map (Function.eval (branch i))) from
        (continuous_eval_const _).measurable.aestronglyMeasurable),(hObs (branch i)).map_eq]
    exact integral_criticalRingLocalBrownianLaw_eval_zero _
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun I ℝ).toBasis fun i j ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply,ContinuousLinearMap.toBilinForm_apply,
    covarianceBilin_apply_eq_cov,covariance_map]
  · have hInner (a : I) : (fun x : E ↦ ⟪(EuclideanSpace.basisFun I ℝ).toBasis a,x⟫_ℝ) =
        fun x ↦ x a := by ext; simp [PiLp.inner_apply]
    rw [hInner i,hInner j,covarianceBilin_multivariateGaussian hS]
    have hRight : ((EuclideanSpace.basisFun I ℝ).toBasis i : E) ⬝ᵥ S *ᵥ
        ((EuclideanSpace.basisFun I ℝ).toBasis j : E) = S i j := by simp
    rw [hRight]
    exact hCov i j
  any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
  · exact A.continuous.measurable.aemeasurable
  · exact IsGaussian.memLp_two_id (μ := μ.map A)

end NHBandPoisson
