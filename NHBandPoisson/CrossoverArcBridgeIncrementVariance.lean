module

public import NHBandPoisson.CrossoverPalmGaussianCancellation
public import NHBandPoisson.CrossoverBrownianDriverCovariance

/-! Disjoint increments of the bridge give the uniform Gaussian
bound and phase cancellation for alternating short-arc words. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

private theorem memLp_crossoverBrownianBridge_eval (T : ℝ) (s : unitInterval) :
    MemLp (fun f : P ↦ f s) 2 (crossoverBrownianBridgePathLaw T : Measure P) := by
  let _ := isGaussian_crossoverBrownianBridgePathLaw T
  let e : P→L[ℝ]ℝ := ContinuousMap.evalCLM ℝ s
  exact (IsGaussian.memLp_two_id (μ:=(crossoverBrownianBridgePathLaw T:Measure P))).continuousLinearMap_comp e

private theorem covariance_crossoverBrownianBridge_increment {T : ℝ} (hT : 0≤T)
    (a b c d : unitInterval) (hab : (a:ℝ)≤b) (hcd : (c:ℝ)≤d)
    (hsep : (b:ℝ)≤c ∨ (d:ℝ)≤a) :
    covariance (fun f : P ↦ f b-f a) (fun f : P ↦ f d-f c)
      (crossoverBrownianBridgePathLaw T : Measure P) =
      -T*((b:ℝ)-a)*((d:ℝ)-c) := by
  rw [covariance_fun_sub_fun_sub (memLp_crossoverBrownianBridge_eval T b)
    (memLp_crossoverBrownianBridge_eval T a) (memLp_crossoverBrownianBridge_eval T d)
    (memLp_crossoverBrownianBridge_eval T c)]
  simp only [covariance_crossoverBrownianBridge_eval hT, unitIntervalBridgeCovarianceKernel]
  rcases hsep with h | h
  · rw [min_eq_left (h.trans hcd), min_eq_left h, min_eq_left (hab.trans (h.trans hcd)),
      min_eq_left (hab.trans h)]
    ring
  · rw [min_eq_right (h.trans hab), min_eq_right (hcd.trans (h.trans hab)), min_eq_right h,
      min_eq_right (hcd.trans h)]
    ring

theorem variance_crossoverBrownianBridge_disjoint_increment_sum {I : Type*} [Fintype I]
    {T : ℝ} (hT : 0≤T) (a b : I→unitInterval) (hab : ∀ i, (a i:ℝ)≤b i)
    (hsep : ∀ i j, i≠j → (b i:ℝ)≤a j ∨ (b j:ℝ)≤a i) :
    let s := ∑ i, ((b i:ℝ)-a i)
    variance (fun f : P ↦ ∑ i, (f (b i)-f (a i))) (crossoverBrownianBridgePathLaw T : Measure P) =
      T*(s-s^2) := by
  classical
  intro s
  let μ := (crossoverBrownianBridgePathLaw T : Measure P)
  let X (i : I) (f : P) := f (b i)-f (a i)
  let d (i : I) : ℝ := (b i:ℝ)-a i
  have hX (i : I) : MemLp (X i) 2 μ :=
    (memLp_crossoverBrownianBridge_eval T (b i)).sub (memLp_crossoverBrownianBridge_eval T (a i))
  have hCov (i j : I) : covariance (X i) (X j) μ =
      T*((if i=j then d i else 0)-d i*d j) := by
    by_cases h : i=j
    · subst j
      unfold X
      rw [covariance_fun_sub_fun_sub (memLp_crossoverBrownianBridge_eval T (b i))
        (memLp_crossoverBrownianBridge_eval T (a i)) (memLp_crossoverBrownianBridge_eval T (b i))
        (memLp_crossoverBrownianBridge_eval T (a i))]
      simp only [d, covariance_crossoverBrownianBridge_eval hT, unitIntervalBridgeCovarianceKernel,
        min_self, min_eq_left (hab i), min_eq_right (hab i), ite_true]
      ring
    · simp only [ite_eq_right h, zero_sub]
      refine (covariance_crossoverBrownianBridge_increment hT (a i) (b i) (a j) (b j)
        (hab i) (hab j) (hsep i j h)).trans ?_
      unfold d
      ring
  change variance (fun f : P ↦ ∑ i, X i f) μ = _
  have hM : Measurable (fun f : P ↦ ∑ i, X i f) := Finset.measurable_fun_sum _ fun i _ ↦
    ((continuous_eval_const (b i)).sub (continuous_eval_const (a i))).measurable
  rw [← covariance_self hM.aemeasurable, covariance_fun_sum_fun_sum hX hX]
  simp_rw [hCov, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, s, d, pow_two]

theorem variance_crossoverBrownianBridge_disjoint_increment_sum_le {I : Type*} [Fintype I]
    {T : ℝ} (hT : 0≤T) (a b : I→unitInterval) (hab : ∀ i, (a i:ℝ)≤b i)
    (hsep : ∀ i j, i≠j → (b i:ℝ)≤a j ∨ (b j:ℝ)≤a i) :
    variance (fun f : P ↦ ∑ i, (f (b i)-f (a i))) (crossoverBrownianBridgePathLaw T : Measure P) ≤ T/4 := by
  rw [variance_crossoverBrownianBridge_disjoint_increment_sum hT a b hab hsep]
  let s : ℝ := ∑ i, ((b i:ℝ)-a i)
  have h : s-s^2≤1/4 := by nlinarith only [sq_nonneg (s-1/2)]
  exact (mul_le_mul_of_nonneg_left h hT).trans_eq (by ring)

end NHBandPoisson
