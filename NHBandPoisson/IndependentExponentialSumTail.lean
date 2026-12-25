module

public import NHBandPoisson.IndependentRealSumWithShift
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! An independent exponential summand gives an exact renormalized tail limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem measureReal_independentExponentialSum_Ioi {β : ℝ} (hβ : 0 < β)
    (Q : ProbabilityMeasure ℝ) (t : ℝ) :
    let E : ProbabilityMeasure ℝ := ⟨expMeasure β,isProbabilityMeasure_expMeasure hβ⟩
    Real.exp (β*t)*(independentRealSumWithShiftLaw 0 E Q : Measure ℝ).real (Ioi t) =
      ∫ y, min (Real.exp (β*t)) (Real.exp (β*y)) ∂(Q : Measure ℝ) := by
  intro E
  let F (p : ℝ × ℝ) := 0+p.1+p.2
  let U := F ⁻¹' Ioi t
  let μ := (Q : Measure ℝ)
  let ν := expMeasure β
  have hF : Measurable F := (measurable_fst.const_add _).add measurable_snd
  have hU : MeasurableSet U := hF measurableSet_Ioi
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure hβ
  have hSection (y : ℝ) : (fun x ↦ (x,y)) ⁻¹' U = Ioi (t-y) := by
    ext x
    change t < 0+x+y ↔ t-y < x
    rw [zero_add,sub_lt_iff_lt_add]
  have hTail (s : ℝ) : ν.real (Ioi s) = min 1 (Real.exp (-β*s)) := by
    change (expMeasure β).real (Ioi s) = _
    let _ := isProbabilityMeasure_expMeasure hβ
    rw [← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic,← cdf_eq_real,cdf_expMeasure_eq hβ]
    by_cases hs : 0 ≤ s
    · simp [hs,neg_mul,mul_nonneg hβ.le hs]
    · simp [hs,mul_nonpos_of_nonneg_of_nonpos hβ.le (le_of_not_ge hs)]
  have hI : (independentRealSumWithShiftLaw 0 E Q : Measure ℝ).real (Ioi t) =
      ∫ y, min 1 (Real.exp (-β*(t-y))) ∂μ := by
    change (((ν.prod μ).map F) (Ioi t)).toReal = _
    rw [Measure.map_apply hF measurableSet_Ioi,Measure.prod_apply_symm hU]
    simp_rw [hSection]
    have hMeas : Measurable (fun y : ℝ ↦ min 1 (Real.exp (-β*(t-y)))) := by fun_prop
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_min zero_le_one (Real.exp_nonneg _))
      hMeas.aestronglyMeasurable]
    congr 1
    apply lintegral_congr
    intro y
    rw [← hTail]
    change ν (Ioi (t-y)) = ENNReal.ofReal (ν (Ioi (t-y))).toReal
    rw [ENNReal.ofReal_toReal (measure_ne_top ν _)]
  rw [hI,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [mul_min_of_nonneg _ _ (Real.exp_nonneg _),mul_one,← Real.exp_add]
  have he : β*t+-β*(t-y) = β*y := by ring
  rw [he]

theorem tendsto_exp_mul_measureReal_independentExponentialSum_Ioi {β : ℝ} (hβ : 0 < β)
    (Q : ProbabilityMeasure ℝ) (hI : Integrable (fun y ↦ Real.exp (β*y)) (Q : Measure ℝ)) :
    let E : ProbabilityMeasure ℝ := ⟨expMeasure β,isProbabilityMeasure_expMeasure hβ⟩
    Tendsto (fun t ↦ Real.exp (β*t)*(independentRealSumWithShiftLaw 0 E Q : Measure ℝ).real (Ioi t))
      atTop (𝓝 (∫ y, Real.exp (β*y) ∂(Q : Measure ℝ))) := by
  intro E
  let G (t y : ℝ) := min (Real.exp (β*t)) (Real.exp (β*y))
  have hG (t : ℝ) : Measurable (G t) := by unfold G; fun_prop
  have hBound : ∀ᶠ t : ℝ in atTop, ∀ᵐ y ∂(Q : Measure ℝ), ‖G t y‖ ≤ Real.exp (β*y) :=
    Eventually.of_forall fun t ↦ ae_of_all _ fun y ↦ by
      change ‖min (Real.exp (β*t)) (Real.exp (β*y))‖ ≤ _
      rw [Real.norm_of_nonneg (le_min (Real.exp_nonneg _) (Real.exp_nonneg _))]
      exact min_le_right _ _
  have hLim : ∀ᵐ y ∂(Q : Measure ℝ), Tendsto (fun t ↦ G t y) atTop (𝓝 (Real.exp (β*y))) := by
    refine ae_of_all _ fun y ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop y] with t ht
    exact (min_eq_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hβ.le))).symm
  have h := tendsto_integral_filter_of_dominated_convergence (fun y ↦ Real.exp (β*y))
    (Eventually.of_forall fun t ↦ (hG t).aestronglyMeasurable) hBound hI hLim
  exact h.congr fun t ↦ (measureReal_independentExponentialSum_Ioi hβ Q t).symm

end NHBandPoisson
