module

public import NHBandPoisson.PoissonSwitchBridgeMarginals
public import NHBandPoisson.UnitIntervalProfileEnergy
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The mean integrated squared Brownian bridge is one sixth
of its variance rate. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 7500000 in
theorem integrable_sq_eval_and_integral_poissonSwitchBrownianBridgePathLaw (t : unitInterval) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    Integrable (fun f ↦ (f t)^2) μ ∧
      (∫ f, (f t)^2 ∂μ) = poissonSwitchVarianceRate*((t:ℝ)-(t:ℝ)^2) := by
  intro μ
  let T : Fin 3 → unitInterval := ![0,t,1]
  have hT : Monotone T := Fin.monotone_iff_le_succ.mpr (fun i : Fin 2 ↦ by
    fin_cases i
    · exact t.2.1
    · exact t.2.2)
  let E := poissonInterpolatedSwitchPathEval T
  let ρ := (poissonSwitchBrownianBridgePathLaw.map E : Measure (Fin 3 → ℝ))
  have hE : Measurable E := (continuous_poissonInterpolatedSwitchPathEval T).measurable
  obtain ⟨hGaussian,hMean,hCov⟩ :=
    poissonSwitchBrownianBridgePathLaw_gaussian_marginal T hT (by rfl) (by rfl)
  have hG : IsGaussian ρ := hGaussian
  let X (g : Fin 3 → ℝ) := g 1
  have hX : Measurable X := measurable_pi_apply 1
  have hLp : MemLp X 2 ρ := ((IsGaussian.hasGaussianLaw_id (μ:=ρ)).eval 1).memLp_two
  have hSq : Integrable (fun g ↦ (X g)^2) ρ := hLp.integrable_sq
  have hVar : (∫ g, (X g)^2 ∂ρ) = poissonSwitchVarianceRate*((t:ℝ)-(t:ℝ)^2) := by
    have hc : cov[X,X;ρ] = poissonSwitchVarianceRate*(min (t:ℝ) (t:ℝ)-(t:ℝ)*(t:ℝ)) :=
      hCov 1 1
    have hm : (∫ g, X g ∂ρ) = 0 := hMean 1
    rwa [covariance_self hX.aemeasurable,variance_eq_sub hLp,hm,zero_pow (by decide : (2:ℕ) ≠ 0),
      sub_zero,min_self,← pow_two] at hc
  refine ⟨hSq.comp_measurable hE,?_⟩
  rw [← hVar]
  exact (integral_map hE.aemeasurable ((hX.pow_const 2).aestronglyMeasurable)).symm

set_option maxHeartbeats 10000000 in
theorem integrable_unitIntervalPathEnergy_and_integral_poissonSwitchBrownianBridgePathLaw :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    Integrable unitIntervalPathEnergy μ ∧ (∫ f, unitIntervalPathEnergy f ∂μ) = poissonSwitchVarianceRate/6 := by
  intro μ
  let P := projIcc 0 1 (show (0:ℝ) ≤ 1 from zero_le_one)
  let S (x : C(unitInterval, ℝ) × ℝ) := (x.1 (P x.2))^2
  let σ := poissonSwitchVarianceRate
  have hP : Continuous P := continuous_projIcc
  have hS : Continuous S := (continuous_fst.eval (hP.comp continuous_snd)).pow 2
  have hInt : Integrable S (μ.prod unitIntervalUniformReal) := by
    apply (integrable_prod_iff' hS.measurable.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun t ↦ (integrable_sq_eval_and_integral_poissonSwitchBrownianBridgePathLaw (P t)).1),?_⟩
    have hEq (t : ℝ) : (∫ f, ‖S (f,t)‖ ∂μ) = σ*((P t:ℝ)-(P t:ℝ)^2) := by
      have hN (f : C(unitInterval, ℝ)) : ‖S (f,t)‖ = (f (P t))^2 :=
        Real.norm_of_nonneg (sq_nonneg _)
      simp only [hN]
      exact (integrable_sq_eval_and_integral_poissonSwitchBrownianBridgePathLaw (P t)).2
    simp_rw [hEq]
    have hC : Continuous (fun t ↦ σ*((P t:ℝ)-(P t:ℝ)^2)) :=
      continuous_const.mul ((continuous_subtype_val.comp hP).sub ((continuous_subtype_val.comp hP).pow 2))
    refine ⟨hC.measurable.aestronglyMeasurable,HasFiniteIntegral.of_bounded (C:=2*|σ|) ?_⟩
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_mul]
    have ht : |(P t:ℝ)| ≤ 1 := by rw [abs_of_nonneg (P t).2.1]; exact (P t).2.2
    have hT : (P t:ℝ)^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (P t).2.1 (P t).2.2 2
    have hB : |(P t:ℝ)-(P t:ℝ)^2| ≤ 2 :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg (P t:ℝ))]; linarith)
    simpa only [mul_comm (2:ℝ)] using mul_le_mul_of_nonneg_left hB (abs_nonneg σ)
  refine ⟨hInt.integral_prod_left,?_⟩
  change (∫ f, ∫ t, S (f,t) ∂unitIntervalUniformReal ∂μ) = σ/6
  rw [← integral_prod _ hInt,integral_prod_symm _ hInt]
  simp_rw [show ∀ t : ℝ, (∫ f, S (f,t) ∂μ) = σ*((P t:ℝ)-(P t:ℝ)^2) from
    fun t ↦ (integrable_sq_eval_and_integral_poissonSwitchBrownianBridgePathLaw (P t)).2]
  have hA : ∀ᵐ t ∂unitIntervalUniformReal, t ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hEq : (fun t ↦ σ*((P t:ℝ)-(P t:ℝ)^2)) =ᵐ[unitIntervalUniformReal]
      (fun t ↦ σ*(t-t^2)) := by
    filter_upwards [hA] with t ht
    have he : (P t:ℝ) = t := by
      change max 0 (min 1 t) = t
      rw [min_eq_right ht.2,max_eq_right ht.1]
    rw [he]
  rw [integral_congr_ae hEq,integral_const_mul,unitIntervalUniformReal,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 from zero_le_one)]
  have hPoly : (∫ t in (0:ℝ)..1, t-t^2) = 1/6 := by
    have h₁ : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
      continuous_id.intervalIntegrable _ _
    have h₂ : IntervalIntegrable (fun t : ℝ ↦ t^2) volume 0 1 :=
      (continuous_id.pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h₁ h₂,integral_id,integral_pow]
    norm_num
  rw [hPoly]
  ring

end NHBandPoisson.PlanarPoissonSample
