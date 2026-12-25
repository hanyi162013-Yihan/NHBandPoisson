module

public import NHBandPoisson.UnitExponentialMoments
public import NHBandPoisson.RealProbabilityQuantile

/-! The upper-tail probability of a rate-one exponential is uniform
and can generate any real law through its lower quantile. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem map_unitExp_inverseTail_eq_uniformUnitLevelMeasure :
    (expMeasure 1).map (fun x : ℝ ↦ Real.exp (-x)) = uniformUnitLevelMeasure := by
  let E (x : ℝ) := Real.exp (-x)
  have hE : Measurable E := (Real.continuous_exp.comp continuous_neg).measurable
  have hProb : IsProbabilityMeasure ((expMeasure 1).map E) :=
    (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).mpr inferInstance
  apply Measure.ext_of_Iic
  intro u
  rw [Measure.map_apply hE measurableSet_Iic]
  rcases le_or_gt u 0 with hu₀ | hu₀
  · have he : E ⁻¹' Iic u = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (Real.exp_pos (-x)).not_ge ((show E x ≤ u from hx).trans hu₀)
    rw [he,measure_empty,uniformUnitLevelMeasure_Iic (hu₀.trans zero_le_one),ENNReal.ofReal_eq_zero.mpr hu₀]
  by_cases hu₁ : u ≤ 1
  · let t := -Real.log u
    have ht : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos hu₀.le hu₁)
    have he : E ⁻¹' Iic u = Ici t := by
      ext x
      change Real.exp (-x) ≤ u ↔ -Real.log u ≤ x
      rw [← Real.log_le_log_iff (Real.exp_pos (-x)) hu₀,Real.log_exp]
      constructor <;> intro h <;> linarith
    have hAtom : (expMeasure 1) {t} = 0 :=
      (withDensity_absolutelyContinuous volume (exponentialPDF 1)) (measure_singleton _)
    have hM : (expMeasure 1) (Ioi t) = (expMeasure 1) (Ici t) :=
      measure_congr (Ioi_ae_eq_Ici' hAtom)
    have hT : (expMeasure 1).real (Ioi t) = u := by
      rw [real_unitExp_Ioi ht,show -t = Real.log u by unfold t; ring,Real.exp_log hu₀]
    rw [he,← hM,uniformUnitLevelMeasure_Iic hu₁,← hT,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · have hU : uniformUnitLevelMeasure (Iic u) = 1 := by
      rw [← measure_univ (μ:=uniformUnitLevelMeasure)]
      apply measure_congr
      filter_upwards [ae_mem_Ioo_uniformUnitLevelMeasure] with v hv
      simp only [mem_Iic,mem_univ,eq_iff_iff,iff_true]
      exact hv.2.le.trans (le_of_not_ge hu₁)
    rw [hU,← measure_univ (μ:=expMeasure 1)]
    apply measure_congr
    filter_upwards [ae_unitExp_nonneg] with x hx
    have hExp : E x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    change (E x ≤ u) = True
    exact propext (iff_true_intro (hExp.trans (le_of_not_ge hu₁)))

theorem map_unitExp_probabilityQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (expMeasure 1).map (fun x : ℝ ↦ realProbabilityQuantile μ (Real.exp (-x))) = μ := by
  let E (x : ℝ) := Real.exp (-x)
  have hE : Measurable E := (Real.continuous_exp.comp continuous_neg).measurable
  change (expMeasure 1).map (realProbabilityQuantile μ ∘ E) = μ
  rw [← Measure.map_map (measurable_realProbabilityQuantile μ) hE,
    show (expMeasure 1).map E = uniformUnitLevelMeasure from map_unitExp_inverseTail_eq_uniformUnitLevelMeasure,
    map_realProbabilityQuantile_uniformUnitLevelMeasure]

end NHBandPoisson
