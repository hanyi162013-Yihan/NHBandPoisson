module

public import NHBandPoisson.PoissonNearestSmallGapGeometry
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! A fixed integrable envelope and a null score boundary allow
dominated convergence of the scaled nearest-pair gap density. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology Classical

namespace NHBandPoisson.PlanarPoissonSample

def nearestPairGapDensity (r : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  nearestPairPolarDensity r (polarPairGapRescale r p)

def nearestPairGapLimitDensity (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  if p.2.1 < Real.cos p.2.2 - Real.cos p.1.2 then
    p.1.1^2 * Real.exp (-(Real.pi*p.1.1^2)) else 0

def nearestPairGapEnvelope (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  p.1.1*(p.1.1+2)*Real.exp (-(Real.pi*p.1.1^2)) * (Iio (2 : ℝ)).indicator 1 p.2.1

theorem nearestPairGapDensity_eq_if {r : ℝ} (hr : 0 < r) {p : (ℝ × ℝ) × (ℝ × ℝ)}
    (hp : p ∈ polarPairPositiveRadii) :
    nearestPairGapDensity r p = if 0 < nearestPairGapScore r p then
      p.1.1*(p.1.1+r*p.2.1)*Real.exp (-nearestPairGapVoidArea r p) else 0 := by
  change p.1.1*(p.1.1+r*p.2.1)*distinctNearestPairDensity 0 (r : ℂ) (nearestPairGapPoint r p) = _
  have h := nearestPairGapPoint_eligible_iff hr hp
  by_cases he : nearestPairGapPoint r p ∈ distinctNearestPairEligible 0 (r : ℂ)
  · rw [distinctNearestPairDensity, indicator_of_mem he, ite_eq_left (h.mp he)]
    rfl
  · rw [distinctNearestPairDensity, indicator_of_notMem he, ite_eq_right (he ∘ h.mpr), mul_zero]

theorem nearestPairGapDensity_nonneg_le {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) {p : (ℝ × ℝ) × (ℝ × ℝ)}
    (hp : p ∈ polarPairPositiveRadii) :
    0 ≤ nearestPairGapDensity r p ∧ nearestPairGapDensity r p ≤ nearestPairGapEnvelope p := by
  have h₁ : 0 < p.1.1 := hp.1.1
  have h₂ : 0 < p.2.1 := hp.2.1
  rw [nearestPairGapDensity_eq_if hr hp]
  by_cases h : 0 < nearestPairGapScore r p
  · have hLt : p.2.1 ∈ Iio (2 : ℝ) :=
      gap_lt_two_of_nearestPairGapPoint_eligible hr hp ((nearestPairGapPoint_eligible_iff hr hp).mpr h)
    rw [ite_eq_left h, nearestPairGapEnvelope, indicator_of_mem hLt, Pi.one_apply, mul_one]
    refine ⟨by positivity, mul_le_mul ?_ ?_ (Real.exp_nonneg _) (by positivity)⟩
    · apply mul_le_mul_of_nonneg_left _ h₁.le
      have hlt := gap_lt_two_of_nearestPairGapPoint_eligible hr hp ((nearestPairGapPoint_eligible_iff hr hp).mpr h)
      exact add_le_add le_rfl ((mul_le_of_le_one_left h₂.le hr₁).trans hlt.le)
    · exact Real.exp_le_exp.mpr (neg_le_neg (nearestPairGapVoidArea_bounds hr.le hp).1)
  · rw [ite_eq_right h]
    refine ⟨le_rfl, ?_⟩
    unfold nearestPairGapEnvelope
    by_cases hS : p.2.1 ∈ Iio (2 : ℝ)
    · rw [indicator_of_mem hS, Pi.one_apply, mul_one]
      positivity
    · rw [indicator_of_notMem hS, mul_zero]

theorem integrable_nearestPairGapEnvelope :
    IntegrableOn nearestPairGapEnvelope polarPairPositiveRadii (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let H (x : ℝ) := x*(x+2)*Real.exp (-(Real.pi*x^2))
  let B := (Iio (2 : ℝ)).indicator (1 : ℝ → ℝ)
  have hL : Integrable (fun x : ℝ ↦ x * Real.exp (-(Real.pi*x^2))) ν := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq Real.pi_pos (by norm_num : (-1 : ℝ) < 1)
    simpa only [Real.rpow_one, neg_mul, IntegrableOn, ν] using h
  have hS : Integrable (fun x : ℝ ↦ x^2 * Real.exp (-(Real.pi*x^2))) ν := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq Real.pi_pos (by norm_num : (-1 : ℝ) < 2)
    simpa only [Real.rpow_two, neg_mul, IntegrableOn, ν] using h
  have hH : Integrable H ν := by
    apply (hS.add (hL.const_mul 2)).congr
    exact ae_of_all _ fun x ↦ by unfold H; simp only [Pi.add_apply]; ring
  have hFin : ν (Iio (2 : ℝ)) ≠ ∞ := by
    change ((volume : Measure ℝ).restrict (Ioi 0)) (Iio (2 : ℝ)) ≠ ∞
    rw [Measure.restrict_apply measurableSet_Iio]
    exact ne_top_of_le_ne_top
      (show (volume : Measure ℝ) (Icc 0 2) ≠ ∞ from measure_Icc_lt_top.ne)
      (measure_mono fun _ h ↦ ⟨h.2.le, h.1.le⟩)
  have hB : Integrable B ν :=
    (integrable_indicator_iff measurableSet_Iio).mpr (integrableOn_const hFin)
  change Integrable nearestPairGapEnvelope (volume.restrict polarPairPositiveRadii)
  rw [restrict_volume_polarPairPositiveRadii]
  exact (hH.comp_fst polarAngleMeasure).op_fst_snd (by fun_prop)
    ⟨1, fun x y : ℝ ↦ by simp [norm_mul]⟩ (hB.comp_fst polarAngleMeasure)

theorem ae_gap_ne_cos_difference :
    ∀ᵐ p ∂((volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict polarPairPositiveRadii),
      p.2.1 ≠ Real.cos p.2.2 - Real.cos p.1.2 := by
  apply ae_mono Measure.restrict_le_self
  change ∀ᵐ p ∂(volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))),
    p.2.1 ≠ Real.cos p.2.2 - Real.cos p.1.2
  rw [ae_iff]
  simp only [not_not]
  let E := {p : (ℝ × ℝ) × (ℝ × ℝ) | p.2.1 = Real.cos p.2.2 - Real.cos p.1.2}
  change (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) E = 0
  have hE : MeasurableSet E := measurableSet_eq_fun (measurable_fst.comp measurable_snd)
    ((Real.continuous_cos.measurable.comp (measurable_snd.comp measurable_snd)).sub
      (Real.continuous_cos.measurable.comp (measurable_snd.comp measurable_fst)))
  rw [Measure.volume_eq_prod]
  apply Measure.measure_prod_null_of_ae_null hE
  apply ae_of_all
  intro x
  have hX : MeasurableSet (Prod.mk x ⁻¹' E) := hE.preimage measurable_prodMk_left
  change (volume : Measure (ℝ × ℝ)) (Prod.mk x ⁻¹' E) = 0
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hX]
  have hZero (t : ℝ) : (volume : Measure ℝ) ((fun s : ℝ ↦ (s, t)) ⁻¹' (Prod.mk x ⁻¹' E)) = 0 := by
    change volume ({Real.cos t - Real.cos x.2} : Set ℝ) = 0
    exact measure_singleton _
  simp_rw [hZero, lintegral_zero]

set_option maxHeartbeats 13500000 in
theorem tendsto_nearestPairGapDensity {p : (ℝ × ℝ) × (ℝ × ℝ)} (hp : p ∈ polarPairPositiveRadii)
    (hNe : p.2.1 ≠ Real.cos p.2.2 - Real.cos p.1.2) :
    Tendsto (fun r ↦ nearestPairGapDensity r p) (𝓝[>] (0 : ℝ)) (𝓝 (nearestPairGapLimitDensity p)) := by
  have hR : 0 < p.1.1 := hp.1.1
  have hPos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hS : Continuous (fun r ↦ nearestPairGapScore r p) := by unfold nearestPairGapScore; fun_prop
  have hScore : Tendsto (fun r ↦ nearestPairGapScore r p) (𝓝[>] (0 : ℝ)) (𝓝 (nearestPairGapScore 0 p)) :=
    hS.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hAt₀ : nearestPairGapScore 0 p = 2*p.1.1*(Real.cos p.2.2 - Real.cos p.1.2 - p.2.1) := by
    unfold nearestPairGapScore
    ring
  have hArea : Tendsto (fun r ↦ nearestPairGapVoidArea r p) (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi*p.1.1^2)) := by
    have hF : Continuous (fun r : ℝ ↦ Real.pi*(p.1.1+r*(p.2.1+2))^2) := by fun_prop
    have hUpper := (hF.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [zero_mul, add_zero] at hUpper
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (hPos.mono fun _ hr ↦ (nearestPairGapVoidArea_bounds hr.le hp).1)
      (hPos.mono fun _ hr ↦ (nearestPairGapVoidArea_bounds hr.le hp).2)
  by_cases h : p.2.1 < Real.cos p.2.2 - Real.cos p.1.2
  · rw [nearestPairGapLimitDensity, ite_eq_left h]
    have hAt : 0 < nearestPairGapScore 0 p := by
      rw [hAt₀]
      exact mul_pos (by positivity) (sub_pos.mpr h)
    have hExp := Real.continuous_exp.continuousAt.tendsto.comp hArea.neg
    have hPoly : Continuous (fun r : ℝ ↦ p.1.1*(p.1.1+r*p.2.1)) := by fun_prop
    have hPolyLim := (hPoly.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [zero_mul, add_zero, ← pow_two] at hPolyLim
    apply (hPolyLim.mul hExp).congr'
    filter_upwards [hPos, hScore.eventually (Ioi_mem_nhds hAt)] with r hr hs
    rw [nearestPairGapDensity_eq_if hr hp, ite_eq_left hs, Function.comp_apply]
  · rw [nearestPairGapLimitDensity, ite_eq_right h]
    have hAt : nearestPairGapScore 0 p < 0 := by
      rw [hAt₀]
      exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hNe)))
    apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
    filter_upwards [hPos, hScore.eventually (Iio_mem_nhds hAt)] with r hr hs
    rw [nearestPairGapDensity_eq_if hr hp, ite_eq_right (not_lt_of_ge hs.le)]

theorem tendsto_nearestAtomDistanceDisagreement_div_integral :
    Tendsto (fun r ↦ nearestAtomDistanceDisagreement r / r) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p in polarPairPositiveRadii, nearestPairGapLimitDensity p)) := by
  let μ := (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict polarPairPositiveRadii
  have hPos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hOne : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have hp : ∀ᵐ p ∂μ, p ∈ polarPairPositiveRadii := ae_restrict_mem measurableSet_polarPairPositiveRadii
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) nearestPairGapEnvelope
    (Eventually.of_forall fun r ↦ ((measurable_nearestPairPolarDensity r).comp
      (measurable_polarPairGapRescale r)).aestronglyMeasurable)
    ((hPos.and hOne).mono fun r hr ↦ hp.mono fun p hp ↦ by
      have h := nearestPairGapDensity_nonneg_le hr.1 hr.2.le hp
      change ‖nearestPairGapDensity r p‖ ≤ nearestPairGapEnvelope p
      rw [Real.norm_of_nonneg h.1]
      exact h.2)
    integrable_nearestPairGapEnvelope
    ((hp.and ae_gap_ne_cos_difference).mono fun _ h ↦ tendsto_nearestPairGapDensity h.1 h.2)
  exact h.congr' (hPos.mono fun _ hr ↦ (nearestAtomDistanceDisagreement_div_eq_gapIntegral hr).symm)

end NHBandPoisson.PlanarPoissonSample
