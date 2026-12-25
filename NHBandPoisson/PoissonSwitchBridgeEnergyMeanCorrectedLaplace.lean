module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyMeanCorrectedTruncation
public import NHBandPoisson.PoissonSwitchBridgeEnergyLaplace
public import NHBandPoisson.LogOneAddQuadraticBounds

/-! The log-Laplace difference for the mean-corrected approximation
is exactly the sum of the omitted quadratic log defects. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyPartialLaplace (a : ℝ) (N : ℕ) : ℝ :=
  ∫ f, Real.exp (-a*poissonSwitchBridgeEnergyPartialSum N f)
    ∂(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))

def poissonSwitchBridgeEnergyMeanCorrectedLaplace (a : ℝ) (N : ℕ) : ℝ :=
  Real.exp (-a*poissonSwitchBridgeEnergyOmittedMean N) * poissonSwitchBridgeEnergyPartialLaplace a N

def poissonSwitchBridgeEnergyLaplaceLogDefect (a : ℝ) (k : ℕ) : ℝ :=
  a * poissonSwitchBridgeSineVariance k -
    Real.log (1+2*a*poissonSwitchBridgeSineVariance k)/2

theorem poissonSwitchBridgeEnergyLaplace_pos {a : ℝ} (ha : 0 ≤ a) :
    0 < poissonSwitchBridgeEnergyLaplace a := by
  by_cases h : a = 0
  · simp [h, poissonSwitchBridgeEnergyLaplace]
  · have hA : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
    let x := Real.sqrt (2*a*poissonSwitchVarianceRate)
    have hx : 0 < x := Real.sqrt_pos.mpr
      (mul_pos (mul_pos (by norm_num) hA) poissonSwitchVarianceRate_pos)
    unfold poissonSwitchBridgeEnergyLaplace
    rw [ite_eq_right h]
    exact Real.sqrt_pos.mpr (div_pos hx (Real.sinh_pos_iff.mpr hx))

theorem poissonSwitchBridgeEnergyPartialLaplace_pos {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    0 < poissonSwitchBridgeEnergyPartialLaplace a N := by
  unfold poissonSwitchBridgeEnergyPartialLaplace
  rw [integral_exp_neg_mul_poissonSwitchBridgeEnergyPartialSum N ha]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (Finset.prod_pos fun k _ ↦
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (mul_nonneg (by norm_num) ha) (poissonSwitchBridgeSineVariance_pos k).le)))

theorem poissonSwitchBridgeEnergyLaplaceLogDefect_bounds {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    (a*poissonSwitchBridgeSineVariance k)^2 / (1+2*a*poissonSwitchBridgeSineVariance k) ≤
      poissonSwitchBridgeEnergyLaplaceLogDefect a k ∧
      poissonSwitchBridgeEnergyLaplaceLogDefect a k ≤ (a*poissonSwitchBridgeSineVariance k)^2 := by
  let b := a*poissonSwitchBridgeSineVariance k
  have hb : 0 ≤ b := mul_nonneg ha (poissonSwitchBridgeSineVariance_pos k).le
  have h := log_one_add_quadratic_defect_bounds (show 0 ≤ 2*b by positivity)
  have he : 2*a*poissonSwitchBridgeSineVariance k = 2*b := by unfold b; ring
  unfold poissonSwitchBridgeEnergyLaplaceLogDefect
  rw [he]
  change b^2/(1+2*b) ≤ b - Real.log (1+2*b)/2 ∧ b - Real.log (1+2*b)/2 ≤ b^2
  have he' : (2*b)^2/(2*(1+2*b)) = 2*(b^2/(1+2*b)) := by
    have hp : 0 < 1+2*b := by positivity
    field_simp [hp.ne']
  rw [he'] at h
  constructor
  · linarith [h.1]
  · nlinarith [h.2]

theorem tendsto_poissonSwitchBridgeEnergyOmittedMean :
    Tendsto poissonSwitchBridgeEnergyOmittedMean atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹) atTop (𝓝 0)).const_mul
      (poissonSwitchVarianceRate/Real.pi^2)
  have h' : Tendsto (fun n : ℕ ↦ poissonSwitchVarianceRate/(Real.pi^2*(n:ℝ))) atTop (𝓝 0) := by
    refine (show Tendsto (fun n : ℕ ↦ (poissonSwitchVarianceRate/Real.pi^2)*(n:ℝ)⁻¹)
      atTop (𝓝 0) by simpa using h).congr fun n ↦ ?_
    rw [div_mul_eq_div_div, div_eq_mul_inv (poissonSwitchVarianceRate/Real.pi^2)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h' ?_ ?_
  · apply Eventually.of_forall
    intro n
    rw [← integral_poissonSwitchBridgeEnergy_remainder_eq_omittedMean]
    exact integral_nonneg fun f ↦ sub_nonneg.mpr (poissonSwitchBridgeEnergyPartialSum_le n f)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [← integral_poissonSwitchBridgeEnergy_remainder_eq_omittedMean]
    exact integral_poissonSwitchBridgeEnergy_truncation_le hn

private theorem log_poissonSwitchBridgeEnergyPartialLaplace {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    Real.log (poissonSwitchBridgeEnergyPartialLaplace a N) =
      -(∑ k ∈ Finset.range N, Real.log (1+2*a*poissonSwitchBridgeSineVariance k))/2 := by
  have hP (k : ℕ) : 0 < 1+2*a*poissonSwitchBridgeSineVariance k :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (mul_nonneg (by norm_num) ha) (poissonSwitchBridgeSineVariance_pos k).le)
  unfold poissonSwitchBridgeEnergyPartialLaplace
  rw [integral_exp_neg_mul_poissonSwitchBridgeEnergyPartialSum N ha, Real.log_inv,
    Real.log_sqrt (Finset.prod_nonneg fun k _ ↦ (hP k).le), Real.log_prod (fun k _ ↦ (hP k).ne'), neg_div]

theorem hasSum_poissonSwitchBridgeEnergyLaplaceLogDefect {a : ℝ} (ha : 0 ≤ a) :
    HasSum (poissonSwitchBridgeEnergyLaplaceLogDefect a)
      (Real.log (poissonSwitchBridgeEnergyLaplace a) + a*(poissonSwitchVarianceRate/6)) := by
  have hD (k : ℕ) : 0 ≤ poissonSwitchBridgeEnergyLaplaceLogDefect a k :=
    (div_nonneg (sq_nonneg _) (by positivity [ha, poissonSwitchBridgeSineVariance_pos k])).trans
      (poissonSwitchBridgeEnergyLaplaceLogDefect_bounds ha k).1
  refine (hasSum_iff_tendsto_nat_of_nonneg hD _).mpr ?_
  have hE := tendsto_integral_exp_neg_mul_poissonSwitchBridgeEnergyPartialSum ha
  rw [integral_exp_neg_mul_poissonSwitchBrownianBridgeEnergy ha] at hE
  have hLog : Tendsto (fun N ↦ Real.log (poissonSwitchBridgeEnergyPartialLaplace a N)) atTop
      (𝓝 (Real.log (poissonSwitchBridgeEnergyLaplace a))) :=
    (Real.continuousAt_log (poissonSwitchBridgeEnergyLaplace_pos ha).ne').tendsto.comp hE
  have hMean : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, poissonSwitchBridgeSineVariance k)
      atTop (𝓝 (poissonSwitchVarianceRate/6)) := by
    have h := (tendsto_const_nhds (x := poissonSwitchVarianceRate/6)).sub
      tendsto_poissonSwitchBridgeEnergyOmittedMean
    refine (show Tendsto (fun N ↦ poissonSwitchVarianceRate/6 - poissonSwitchBridgeEnergyOmittedMean N)
      atTop (𝓝 (poissonSwitchVarianceRate/6)) by simpa using h).congr fun N ↦ ?_
    unfold poissonSwitchBridgeEnergyOmittedMean
    ring
  refine (hLog.add (hMean.const_mul a)).congr fun N ↦ ?_
  rw [log_poissonSwitchBridgeEnergyPartialLaplace ha]
  simp only [poissonSwitchBridgeEnergyLaplaceLogDefect, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_div]
  ring

theorem log_poissonSwitchBridgeEnergyLaplace_sub_log_meanCorrectedLaplace
    {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    Real.log (poissonSwitchBridgeEnergyLaplace a) -
      Real.log (poissonSwitchBridgeEnergyMeanCorrectedLaplace a N) =
        ∑' k : ℕ, poissonSwitchBridgeEnergyLaplaceLogDefect a (N+k) := by
  let D := poissonSwitchBridgeEnergyLaplaceLogDefect a
  have hD := hasSum_poissonSwitchBridgeEnergyLaplaceLogDefect ha
  have hSplit := hD.summable.sum_add_tsum_nat_add N
  rw [hD.tsum_eq] at hSplit
  have hEq (k : ℕ) : D (N+k) = D (k+N) := by rw [Nat.add_comm]
  change _ = ∑' k : ℕ, D (N+k)
  simp_rw [hEq]
  unfold poissonSwitchBridgeEnergyMeanCorrectedLaplace
  rw [Real.log_mul (Real.exp_pos _).ne' (poissonSwitchBridgeEnergyPartialLaplace_pos ha N).ne',
    Real.log_exp, log_poissonSwitchBridgeEnergyPartialLaplace ha,
    poissonSwitchBridgeEnergyOmittedMean]
  change (∑ k ∈ Finset.range N, poissonSwitchBridgeEnergyLaplaceLogDefect a k) +
    (∑' k : ℕ, D (k+N)) = _ at hSplit
  simp only [poissonSwitchBridgeEnergyLaplaceLogDefect, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_div] at hSplit
  linarith

end NHBandPoisson.PlanarPoissonSample
