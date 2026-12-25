module

public import NHBandPoisson.PoissonCumulativeSwitchGaussianLimit
public import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! The limiting cumulative law is the finite Brownian law evaluated
at times multiplied by the stationary switch variance rate. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory NNReal BigOperators

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBrownianTime (x : ℝ) : ℝ≥0 := (x*poissonSwitchVarianceRate).toNNReal

def poissonSwitchBrownianTimeSet {k : ℕ} (t : Fin (k+1) → ℝ) : Finset ℝ≥0 :=
  Finset.univ.image (poissonSwitchBrownianTime ∘ t)

def poissonSwitchBrownianTimeIndex {k : ℕ} (t : Fin (k+1) → ℝ) (i : Fin (k+1)) :
    poissonSwitchBrownianTimeSet t :=
  ⟨poissonSwitchBrownianTime (t i), Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

def poissonCumulativeSwitchBrownianLaw {k : ℕ} (t : Fin (k+1) → ℝ) :
    ProbabilityMeasure (Fin (k+1) → ℝ) :=
  observationLaw (BrownianReal.projectiveFamily (poissonSwitchBrownianTimeSet t))
    (Measurable.of_eval fun i ↦ measurable_pi_apply (poissonSwitchBrownianTimeIndex t i))

set_option maxHeartbeats 9000000 in
theorem poissonCumulativeSwitchGaussianLimitLaw_eq_Brownian {k : ℕ} (t : Fin (k+1) → ℝ)
    (hT : Monotone t) (hT₀ : t 0 = 0) :
    poissonCumulativeSwitchGaussianLimitLaw t = poissonCumulativeSwitchBrownianLaw t := by
  let S := poissonSwitchBrownianTimeSet t
  let u := poissonSwitchBrownianTimeIndex t
  let μ := BrownianReal.projectiveFamily S
  let X (i : Fin (k+1)) (p : S → ℝ) := p (u i)
  let Y (i : Fin k) (p : S → ℝ) := X i.succ p-X i.castSucc p
  have hNonneg (i : Fin (k+1)) : 0 ≤ t i := hT₀ ▸ hT (Fin.zero_le _)
  have hTime (i : Fin (k+1)) : ((u i).1:ℝ) = t i*poissonSwitchVarianceRate :=
    Real.coe_toNNReal _ (mul_nonneg (hNonneg i) poissonSwitchVarianceRate_nonneg)
  have hS (i j : Fin (k+1)) (h : i ≤ j) : ((u i).1:ℝ) ≤ ((u j).1:ℝ) := by
    rw [hTime,hTime]
    exact mul_le_mul_of_nonneg_right (hT h) poissonSwitchVarianceRate_nonneg
  have hLe (i : Fin k) : i.castSucc ≤ i.succ := by change i.val ≤ i.val+1; omega
  have hXG (i : Fin (k+1)) : HasGaussianLaw (X i) μ :=
    (IsGaussian.hasGaussianLaw_id (μ:=μ)).eval (u i)
  have hYM (i : Fin k) : Measurable (Y i) := (measurable_pi_apply _).sub (measurable_pi_apply _)
  let pr (i : S) : (S → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R:=ℝ) i
  let D : (S → ℝ) →L[ℝ] (Fin k → ℝ) := ContinuousLinearMap.pi fun i ↦ pr (u i.succ)-pr (u i.castSucc)
  have hYGaussian : HasGaussianLaw (fun p i ↦ Y i p) μ :=
    (IsGaussian.hasGaussianLaw_id (μ:=μ)).map D
  have hCov (i j : Fin k) (h : i < j) : cov[Y i,Y j;μ] = 0 := by
    have hIJ : i.succ ≤ j.castSucc := Nat.succ_le_of_lt h
    change cov[X i.succ-X i.castSucc,X j.succ-X j.castSucc;μ] = 0
    rw [covariance_sub_sub (hXG _).memLp_two (hXG _).memLp_two (hXG _).memLp_two (hXG _).memLp_two]
    simp only [X,μ,BrownianReal.covariance_eval_projectiveFamily,NNReal.coe_min,
      min_eq_left (hS _ _ hIJ),min_eq_left (hS _ _ (hIJ.trans (hLe j))),
      min_eq_left (hS _ _ ((hLe i).trans hIJ)),min_eq_left (hS _ _ ((hLe i).trans (hIJ.trans (hLe j))))]
    ring
  have hInd : iIndepFun Y μ := hYGaussian.iIndepFun_of_covariance_eq_zero (fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hCov i j h
    · rw [covariance_comm]
      exact hCov j i h)
  let a (i : Fin k) := t i.castSucc
  let b (i : Fin k) := t i.succ
  have hYLaw (i : Fin k) : μ.map (Y i) = gaussianReal 0 ((b i-a i)*poissonSwitchVarianceRate).toNNReal := by
    rw [(BrownianReal.measurePreserving_eval_sub_eval_projectiveFamily S (u i.succ) (u i.castSucc)).map_eq]
    congr 1
    apply NNReal.eq
    change dist (u i.succ).1 (u i.castSucc).1 = (((b i-a i)*poissonSwitchVarianceRate).toNNReal:ℝ)
    change dist ((u i.succ).1:ℝ) ((u i.castSucc).1:ℝ) = _
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hS _ _ (hLe i))),
      hTime,hTime,Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.mpr (hT (hLe i))) poissonSwitchVarianceRate_nonneg)]
    change t i.succ*poissonSwitchVarianceRate-t i.castSucc*poissonSwitchVarianceRate =
      (t i.succ-t i.castSucc)*poissonSwitchVarianceRate
    ring
  have hIncLaw : μ.map (fun p i ↦ Y i p) =
      (poissonJointSwitchIncrementGaussianLimitLaw a b : Measure (Fin k → ℝ)) := by
    rw [hInd.map_fun_eq_pi_map (fun i ↦ (hYM i).aemeasurable)]
    change Measure.pi (fun i ↦ μ.map (Y i)) =
      Measure.pi (fun i ↦ gaussianReal 0 ((b i-a i)*poissonSwitchVarianceRate).toNNReal)
    simp_rw [hYLaw]
  have hZero : ∀ᵐ p ∂μ, X 0 p = 0 := by
    have he : (u (0:Fin (k+1))).1 = 0 := by
      change (t 0*poissonSwitchVarianceRate).toNNReal = 0
      simp [hT₀]
    have h := BrownianReal.measurePreserving_eval_projectiveFamily (u (0:Fin (k+1)))
    rw [he,gaussianReal_zero_var] at h
    have hD : ∀ᵐ x : ℝ ∂Measure.dirac 0, x = 0 := by simp [ae_dirac_eq]
    exact h.quasiMeasurePreserving.ae hD
  apply ProbabilityMeasure.toMeasure_injective
  change ((poissonJointSwitchIncrementGaussianLimitLaw a b : Measure (Fin k → ℝ))).map
    switchIncrementPrefixSum = μ.map (fun p j ↦ X j p)
  rw [← hIncLaw,Measure.map_map (continuous_switchIncrementPrefixSum k).measurable
    (Measurable.of_eval hYM)]
  apply Measure.map_congr
  filter_upwards [hZero] with p hp
  funext j
  change switchIncrementPrefixSum (fun i ↦ X i.succ p-X i.castSucc p) j = X j p
  rw [switchIncrementPrefixSum_adjacent (fun i ↦ X i p) j,hp,sub_zero]

end NHBandPoisson.PlanarPoissonSample
