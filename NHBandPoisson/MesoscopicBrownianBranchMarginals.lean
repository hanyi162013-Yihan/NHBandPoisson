module

public import NHBandPoisson.CriticalRingLocalBrownianMarginals
public import NHBandPoisson.CriticalRingWindowCommonScaleArcLogVector

/-! Evaluations of two independent Brownian paths form a Gaussian
vector whose covariance vanishes between the two branches. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix ProbabilityTheory

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

def brownianBranchOverlap {ι : Type*} (branch : ι → Bool) (t : ι → unitInterval) : Matrix ι ι ℝ :=
  fun i j ↦ if branch i = branch j then min (t i:ℝ) (t j:ℝ) else 0

def ringBranchEuclideanEval {ι : Type*} (branch : ι → Bool) (t : ι → unitInterval) :
    (Path × Path) →L[ℝ] EuclideanSpace ℝ ι where
  toFun p := WithLp.toLp 2 (fun i ↦ (if branch i then p.2 else p.1) (t i))
  map_add' p q := by
    ext i
    cases h : branch i <;> simp [h]
  map_smul' c p := by
    ext i
    cases h : branch i <;> simp [h]
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    cases branch i
    · change Continuous ((fun f : Path ↦ f (t i)) ∘ (Prod.fst : Path × Path → Path))
      exact (continuous_eval_const (t i)).comp continuous_fst
    · change Continuous ((fun f : Path ↦ f (t i)) ∘ (Prod.snd : Path × Path → Path))
      exact (continuous_eval_const (t i)).comp continuous_snd)


theorem ringBranchEuclideanEval_apply {ι : Type*} (branch : ι → Bool) (t : ι → unitInterval)
    (p : Path × Path) (i : ι) :
    ringBranchEuclideanEval branch t p i = (if branch i then p.2 else p.1) (t i) := rfl

set_option maxHeartbeats 10500000 in
theorem map_independentBrownianBranches_euclideanEval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (branch : ι → Bool) (t : ι → unitInterval)
    (hS : ((3/2:ℝ) • brownianBranchOverlap branch t).PosSemidef) :
    (criticalRingLocalBrownianLaw.prod criticalRingLocalBrownianLaw).map (ringBranchEuclideanEval branch t) =
      centeredMultivariateGaussianProbability ((3/2:ℝ) • brownianBranchOverlap branch t) := by
  let B := (criticalRingLocalBrownianLaw : Measure Path)
  let μ := B.prod B
  let A := ringBranchEuclideanEval branch t
  let S := (3/2:ℝ) • brownianBranchOverlap branch t
  let _ : IsGaussian B := isGaussian_criticalRingLocalBrownianLaw
  let E := EuclideanSpace ℝ ι
  let U (u : unitInterval) (p : Path) := p u
  have hU (u : unitInterval) : MemLp (U u) 2 B :=
    ((IsGaussian.hasGaussianLaw_id (μ := B)).map_fun (ContinuousMap.evalCLM ℝ u)).memLp_two
  have hFst : μ.map Prod.fst = B := by rw [show μ = B.prod B from rfl,Measure.map_fst_prod,measure_univ,one_smul]
  have hSnd : μ.map Prod.snd = B := by rw [show μ = B.prod B from rfl,Measure.map_snd_prod,measure_univ,one_smul]
  have hXX (u v : unitInterval) : cov[U u ∘ Prod.fst,U v ∘ Prod.fst;μ] =
      (3/2)*min (u:ℝ) (v:ℝ) := by
    have h (s : unitInterval) : AEStronglyMeasurable (U s) (μ.map Prod.fst) :=
      hFst.symm ▸ (hU s).aestronglyMeasurable
    rw [← covariance_map (h u) (h v) measurable_fst.aemeasurable,hFst]
    exact covariance_criticalRingLocalBrownianLaw_eval _ _
  have hYY (u v : unitInterval) : cov[U u ∘ Prod.snd,U v ∘ Prod.snd;μ] =
      (3/2)*min (u:ℝ) (v:ℝ) := by
    have h (s : unitInterval) : AEStronglyMeasurable (U s) (μ.map Prod.snd) :=
      hSnd.symm ▸ (hU s).aestronglyMeasurable
    rw [← covariance_map (h u) (h v) measurable_snd.aemeasurable,hSnd]
    exact covariance_criticalRingLocalBrownianLaw_eval _ _
  have hXY (u v : unitInterval) : cov[U u ∘ Prod.fst,U v ∘ Prod.snd;μ] = 0 :=
    covariance_fst_snd_prod (hU u) (hU v)
  apply ProbabilityMeasure.toMeasure_injective
  change μ.map A = multivariateGaussian (0:E) S
  apply IsGaussian.ext
  · simp only [id_eq,integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map (IsGaussian.integrable_id (μ := μ)) A]
    ext i
    let D := (EuclideanSpace.proj (𝕜 := ℝ) i).comp A
    have hI := D.integral_comp_comm (φ := (id : Path × Path → Path × Path)) (IsGaussian.integrable_id (μ := μ))
    change (∫ p, A p i ∂μ) = A (∫ p, p ∂μ) i at hI
    change A (∫ p, p ∂μ) i = 0
    rw [← hI]
    simp_rw [show ∀ p, A p i = (if branch i then p.2 else p.1) (t i) from
      fun p ↦ ringBranchEuclideanEval_apply _ _ _ _]
    cases branch i
    · simp only [Bool.false_eq_true,ite_false]
      change (∫ p, U (t i) p.1 ∂B.prod B) = 0
      rw [integral_fun_fst,probReal_univ,one_smul]
      exact integral_criticalRingLocalBrownianLaw_eval_zero _
    · simp only [ite_true]
      change (∫ p, U (t i) p.2 ∂B.prod B) = 0
      rw [integral_fun_snd,probReal_univ,one_smul]
      exact integral_criticalRingLocalBrownianLaw_eval_zero _
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i j ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply,ContinuousLinearMap.toBilinForm_apply,
    covarianceBilin_apply_eq_cov,covariance_map]
  · have hInner (a : ι) : (fun x : E ↦ ⟪(EuclideanSpace.basisFun ι ℝ).toBasis a,x⟫_ℝ) =
        fun x ↦ x a := by ext; simp [PiLp.inner_apply]
    have hEval (a : ι) : (fun x ↦ ⟪(EuclideanSpace.basisFun ι ℝ).toBasis a,x⟫_ℝ) ∘ A =
        (if branch a then U (t a) ∘ Prod.snd else U (t a) ∘ Prod.fst) := by
      rw [hInner]
      funext p
      change (if branch a then p.2 else p.1) (t a) = _
      cases branch a <;> simp [U]
    rw [hEval i,hEval j,covarianceBilin_multivariateGaussian hS]
    have hRight : ((EuclideanSpace.basisFun ι ℝ).toBasis i : E) ⬝ᵥ S *ᵥ
        ((EuclideanSpace.basisFun ι ℝ).toBasis j : E) = S i j := by simp
    rw [hRight]
    change _ = (3/2)* (if branch i = branch j then min (t i:ℝ) (t j:ℝ) else 0)
    cases branch i <;> cases branch j <;> simp only [Bool.false_eq_true,
      Bool.true_eq_false,ite_false,ite_true,mul_zero] 
    · exact hXX _ _
    · exact hXY _ _
    · rw [covariance_comm]
      exact hXY _ _
    · exact hYY _ _
  any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
  · exact A.continuous.measurable.aemeasurable
  · exact IsGaussian.memLp_two_id (μ := μ.map A)

end NHBandPoisson
