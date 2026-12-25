module

public import NHBandPoisson.UnitIntervalInverseDiscrepancyLaw
public import Mathlib.Topology.ContinuousMap.Compact

/-! Integration of the squared profile is continuous on bounded
sets in the uniform norm. Inversion preserves this energy exactly. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem abs_sub_integral_sq_le_of_uniform_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (hBound : ∀ᵐ t ∂μ, |Y t| ≤ M)
    (hApprox : ∀ᵐ t ∂μ, |X t-Y t| ≤ ε) :
    |(∫ t, (X t)^2 ∂μ)-(∫ t, (Y t)^2 ∂μ)| ≤ ε*(2*M+ε) := by
  have hNormX : ∀ᵐ t ∂μ, |X t| ≤ M+ε := by
    filter_upwards [hBound,hApprox] with t ht he
    have h := abs_add_le (X t-Y t) (Y t)
    rw [sub_add_cancel] at h
    exact h.trans (by linarith)
  have hIntX : Integrable (fun t ↦ (X t)^2) μ := by
    refine ⟨(hX.pow_const 2).aestronglyMeasurable,HasFiniteIntegral.of_bounded (C:=(M+ε)^2) ?_⟩
    filter_upwards [hNormX] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs (X t)]
    exact pow_le_pow_left₀ (abs_nonneg _) ht _
  have hIntY : Integrable (fun t ↦ (Y t)^2) μ := by
    refine ⟨(hY.pow_const 2).aestronglyMeasurable,HasFiniteIntegral.of_bounded (C:=M^2) ?_⟩
    filter_upwards [hBound] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs (Y t)]
    exact pow_le_pow_left₀ (abs_nonneg _) ht _
  rw [← integral_sub hIntX hIntY,← Real.norm_eq_abs]
  have hD : ∀ᵐ t ∂μ, ‖(X t)^2-(Y t)^2‖ ≤ ε*(2*M+ε) := by
    filter_upwards [hBound,hApprox] with t ht he
    rw [Real.norm_eq_abs,show (X t)^2-(Y t)^2 = (X t-Y t)*((X t-Y t)+2*Y t) by ring,abs_mul]
    apply mul_le_mul he _ (abs_nonneg _) hε
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    linarith
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const hD

def unitIntervalPathEnergy (f : C(unitInterval, ℝ)) : ℝ :=
  ∫ x, (f (projIcc 0 1 zero_le_one x))^2 ∂unitIntervalUniformReal

theorem abs_unitIntervalPathEnergy_sub_le (f g : C(unitInterval, ℝ)) :
    |unitIntervalPathEnergy f-unitIntervalPathEnergy g| ≤ dist f g*(2*‖g‖+dist f g) := by
  let P := projIcc 0 1 (show (0:ℝ) ≤ 1 from zero_le_one)
  have hP : Measurable P := (show Continuous P from continuous_projIcc).measurable
  exact abs_sub_integral_sq_le_of_uniform_bound unitIntervalUniformReal
    (f.continuous.measurable.comp hP) (g.continuous.measurable.comp hP)
    (norm_nonneg _) dist_nonneg (Eventually.of_forall fun t ↦ g.norm_coe_le_norm (P t))
    (Eventually.of_forall fun t ↦ by
      rw [← Real.dist_eq]
      exact ContinuousMap.dist_apply_le_dist (P t))

theorem continuous_unitIntervalPathEnergy : Continuous unitIntervalPathEnergy := by
  apply continuous_iff_continuousAt.mpr
  intro f
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hDist : Tendsto (fun g : C(unitInterval, ℝ) ↦ dist g f) (𝓝 f) (𝓝 0) := by
    have hD : Continuous (fun g : C(unitInterval, ℝ) ↦ dist g f) := continuous_id.dist continuous_const
    simpa only [dist_self] using hD.tendsto f
  have h := hDist.mul ((tendsto_const_nhds (x:=2*‖f‖)).add hDist)
  rw [zero_mul] at h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) (Eventually.of_forall fun g ↦ ?_) h
  rw [Real.dist_eq]
  exact abs_unitIntervalPathEnergy_sub_le g f

def unitIntervalProfileEnergy (r : ℝ) (F : unitInterval → unitInterval) : ℝ :=
  ∫ t, (r*unitIntervalProfileDiscrepancy F t)^2 ∂unitIntervalUniformReal

theorem unitIntervalProfileEnergy_eq_inverse (r : ℝ) {F : unitInterval → unitInterval} (hF : Monotone F) :
    unitIntervalProfileEnergy r F = unitIntervalProfileEnergy r (unitIntervalGeneralizedInverse F) := by
  have h := integral_unitIntervalProfileDiscrepancy_eq_inverse_neg hF
    (show Measurable (fun x : ℝ ↦ (r*x)^2) from (measurable_id.const_mul r).pow_const _)
  simpa only [unitIntervalProfileEnergy,mul_neg,neg_sq] using h

theorem abs_unitIntervalProfileEnergy_sub_pathEnergy_le
    (r : ℝ) {F : unitInterval → unitInterval} (hF : Monotone F) (g : C(unitInterval, ℝ))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hApprox : ∀ u : unitInterval, |r*((F u:ℝ)-(u:ℝ))-g u| ≤ ε) :
    |unitIntervalProfileEnergy r F-unitIntervalPathEnergy g| ≤ ε*(2*‖g‖+ε) := by
  let P := projIcc 0 1 (show (0:ℝ) ≤ 1 from zero_le_one)
  have hP : Measurable P := (show Continuous P from continuous_projIcc).measurable
  refine abs_sub_integral_sq_le_of_uniform_bound unitIntervalUniformReal
    ((measurable_unitIntervalProfileDiscrepancy hF).const_mul r) (g.continuous.measurable.comp hP)
    (norm_nonneg _) hε (Eventually.of_forall fun t ↦ g.norm_coe_le_norm (P t)) ?_
  have hSupport : ∀ᵐ t ∂unitIntervalUniformReal, t ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  filter_upwards [hSupport] with t ht
  have hEq : P t = (⟨t,ht⟩ : unitInterval) := by
    apply Subtype.ext
    change max 0 (min 1 t) = t
    rw [min_eq_right ht.2,max_eq_right ht.1]
  change |r*((F (P t):ℝ)-t)-g (P t)| ≤ ε
  rw [hEq]
  exact hApprox ⟨t,ht⟩

end NHBandPoisson
