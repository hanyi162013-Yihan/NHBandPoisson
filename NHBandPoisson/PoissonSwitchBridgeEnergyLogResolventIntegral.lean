module

public import NHBandPoisson.LogQuadraticDefectResolventIntegral
public import NHBandPoisson.PoissonSwitchBridgeSinePowerSums
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Summing the weighted resolvent identity gives an integral
representation of the log-Laplace defect of the omitted modes. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Interval BigOperators

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 2800000 in
theorem intervalIntegrable_and_integral_poissonSwitchBridgeEnergy_log_resolvent
    {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    let x (k : ℕ) := poissonSwitchBridgeSineVariance (N+k)
    let F (t : ℝ) := 2*t*(∑' k : ℕ, (x k)^2/(1+2*t*x k))
    IntervalIntegrable F volume 0 u ∧
      (∫ t in 0..u, F t) = Real.log (poissonSwitchBridgeEnergyLaplace u)-
        Real.log (poissonSwitchBridgeEnergyMeanCorrectedLaplace u N) := by
  intro x F
  let K (k : ℕ) (t : ℝ) := 2*t*(x k)^2/(1+2*t*x k)
  let μ := volume.restrict (Ioc (0:ℝ) u)
  have hx (k : ℕ) : 0 < x k := poissonSwitchBridgeSineVariance_pos (N+k)
  have hK (k : ℕ) :
      IntervalIntegrable (K k) volume 0 u ∧
      (∫ t in 0..u, K k t) = poissonSwitchBridgeEnergyLaplaceLogDefect u (N+k) := by
    obtain ⟨hI,hE⟩ := intervalIntegrable_and_integral_two_mul_weighted_resolvent (w:=(x k)^2) hu (hx k)
    change _ = (x k)^2/(x k)^2*(u*x k-Real.log (1+2*u*x k)/2) at hE
    rw [div_self (pow_ne_zero _ (hx k).ne'),one_mul] at hE
    exact ⟨hI,hE⟩
  have hInt (k : ℕ) : Integrable (K k) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp (hK k).1
  haveI : IsFiniteMeasure μ :=
    ⟨by
      change (volume.restrict (Ioc (0:ℝ) u)) univ < ⊤
      rw [Measure.restrict_apply_univ,Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩
  have hBound (k : ℕ) (t : ℝ) (ht : t ∈ Ioc 0 u) : 0 ≤ K k t ∧ K k t ≤ 2*u*(x k)^2 :=
    two_mul_weighted_resolvent_bounds (hx k).le (sq_nonneg _) (Ioc_subset_Icc_self ht)
  have hKF (k : ℕ) : Measurable (K k) := by unfold K; fun_prop
  have hT : Summable (fun k ↦ (x k)^2) :=
    summable_poissonSwitchBridgeSineVariance_pow_tail (q:=2) (by decide) N
  have hMajor : Summable (fun k ↦ 2*u*(x k)^2) := hT.mul_left _
  have hμ : μ.real univ = u := by
    change (volume.restrict (Ioc (0:ℝ) u)).real univ = u
    rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hu]
  have hS : Summable (fun k ↦ ∫ t, ‖K k t‖ ∂μ) := by
    refine (hMajor.mul_left u).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    calc
      _ ≤ ∫ _, 2*u*(x k)^2 ∂μ := by
        refine integral_mono_ae (hInt k).norm (integrable_const _) ?_
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) u))] with t ht
        rw [Real.norm_of_nonneg (hBound k t ht).1]
        exact (hBound k t ht).2
      _ = _ := by rw [integral_const,hμ,smul_eq_mul]
  have he (t : ℝ) : F t = ∑' k, K k t := by
    unfold F
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    unfold K
    ring
  have hFI : Integrable F μ := by
    refine (integrable_const (μ:=μ) (∑' k, 2*u*(x k)^2)).mono' ?_ ?_
    · have hM : Measurable (fun t : ℝ ↦ ∑' k : ℕ, K k t) := Measurable.tsum hKF
      exact hM.aestronglyMeasurable.congr (ae_of_all _ fun t ↦ (he t).symm)
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) u))] with t ht
      rw [he,Real.norm_of_nonneg (tsum_nonneg fun k ↦ (hBound k t ht).1)]
      exact (hMajor.of_nonneg_of_le (fun k ↦ (hBound k t ht).1) (fun k ↦ (hBound k t ht).2)).tsum_le_tsum
        (fun k ↦ (hBound k t ht).2) hMajor
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mpr hFI,?_⟩
  rw [intervalIntegral.integral_of_le hu,log_poissonSwitchBridgeEnergyLaplace_sub_log_meanCorrectedLaplace hu]
  change (∫ t, F t ∂μ) = _
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hInt hS]
  apply tsum_congr
  intro k
  exact (intervalIntegral.integral_of_le hu).symm.trans (hK k).2

end NHBandPoisson.PlanarPoissonSample
