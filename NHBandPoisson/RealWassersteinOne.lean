module

public import NHBandPoisson.RealProbabilityQuantile
public import NHBandPoisson.RealCouplingTailLowerBound
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The shared-quantile coupling minimizes expected absolute
displacement. The extended cost equals the L¹ tail distance. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

def realQuantileCoupling (μ ν : Measure ℝ) : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨uniformUnitLevelMeasure.map (fun u ↦ (realProbabilityQuantile μ u,realProbabilityQuantile ν u)),
    ⟨by
      rw [Measure.map_apply ((measurable_realProbabilityQuantile μ).prodMk
        (measurable_realProbabilityQuantile ν)) MeasurableSet.univ,preimage_univ,measure_univ]⟩⟩

theorem realQuantileCoupling_marginals (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (realQuantileCoupling μ ν : Measure (ℝ × ℝ)).map Prod.fst = μ ∧
      (realQuantileCoupling μ ν : Measure (ℝ × ℝ)).map Prod.snd = ν := by
  let f (u : ℝ) := (realProbabilityQuantile μ u,realProbabilityQuantile ν u)
  have hf : Measurable f :=
    (measurable_realProbabilityQuantile μ).prodMk (measurable_realProbabilityQuantile ν)
  constructor
  · change (uniformUnitLevelMeasure.map f).map Prod.fst = μ
    rw [Measure.map_map measurable_fst hf]
    exact map_realProbabilityQuantile_uniformUnitLevelMeasure μ
  · change (uniformUnitLevelMeasure.map f).map Prod.snd = ν
    rw [Measure.map_map measurable_snd hf]
    exact map_realProbabilityQuantile_uniformUnitLevelMeasure ν

private theorem realThresholdIndicator_quantile_le_of_cdf_ge
    {μ ν : Measure ℝ} {t u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (h : cdf ν t ≤ cdf μ t) :
    realThresholdIndicator t (realProbabilityQuantile μ u) ≤
      realThresholdIndicator t (realProbabilityQuantile ν u) := by
  by_cases ht : t < realProbabilityQuantile μ u
  · have ht' := (realProbabilityQuantile_gt_iff ν hu).mpr
      (h.trans_lt ((realProbabilityQuantile_gt_iff μ hu).mp ht))
    simp only [realThresholdIndicator,if_pos ht,if_pos ht',le_refl]
  · simp only [realThresholdIndicator,if_neg ht]
    exact realThresholdIndicator_nonneg t (realProbabilityQuantile ν u)

theorem realQuantileCoupling_thresholds_ae_ordered (μ ν : Measure ℝ) (t : ℝ) :
    let π := (realQuantileCoupling μ ν : Measure (ℝ × ℝ))
    (∀ᵐ p ∂π, realThresholdIndicator t p.1 ≤ realThresholdIndicator t p.2) ∨
      (∀ᵐ p ∂π, realThresholdIndicator t p.2 ≤ realThresholdIndicator t p.1) := by
  intro π
  let f (u : ℝ) := (realProbabilityQuantile μ u,realProbabilityQuantile ν u)
  have hf : Measurable f :=
    (measurable_realProbabilityQuantile μ).prodMk (measurable_realProbabilityQuantile ν)
  let A (p : ℝ × ℝ) := realThresholdIndicator t p.1
  let B (p : ℝ × ℝ) := realThresholdIndicator t p.2
  have hA : Measurable A := (measurable_realThresholdIndicator t).comp measurable_fst
  have hB : Measurable B := (measurable_realThresholdIndicator t).comp measurable_snd
  have hπ : π = uniformUnitLevelMeasure.map f := rfl
  rw [hπ]
  rcases le_total (cdf ν t) (cdf μ t) with h | h
  · left
    refine (ae_map_iff hf.aemeasurable (measurableSet_le hA hB)).mpr ?_
    exact ae_mem_Ioo_uniformUnitLevelMeasure.mono fun u hu ↦
      realThresholdIndicator_quantile_le_of_cdf_ge hu h
  · right
    refine (ae_map_iff hf.aemeasurable (measurableSet_le hB hA)).mpr ?_
    exact ae_mem_Ioo_uniformUnitLevelMeasure.mono fun u hu ↦
      realThresholdIndicator_quantile_le_of_cdf_ge hu h

theorem cost_realQuantileCoupling_eq_lintegral_abs_tail_sub
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∫⁻ p, ENNReal.ofReal |p.1-p.2| ∂(realQuantileCoupling μ ν : Measure (ℝ × ℝ))) =
      ∫⁻ t, ENNReal.ofReal |μ.real (Ioi t)-ν.real (Ioi t)| := by
  obtain ⟨h₁,h₂⟩ := realQuantileCoupling_marginals μ ν
  rw [lintegral_abs_sub_eq_lintegral_realThresholdDisagreement]
  exact lintegral_congr fun t ↦
    (ofReal_abs_tail_sub_eq_lintegral_realThresholdDisagreement_of_ae_order h₁ h₂ t
      (realQuantileCoupling_thresholds_ae_ordered μ ν t)).symm

/-- The extended Wasserstein-1 cost between two real probability laws. -/
def realWassersteinOne (P Q : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ π : ProbabilityMeasure (ℝ × ℝ),
    (π : Measure (ℝ × ℝ)).map Prod.fst = (P : Measure ℝ) ∧
    (π : Measure (ℝ × ℝ)).map Prod.snd = (Q : Measure ℝ) ∧
    (∫⁻ p, ENNReal.ofReal |p.1-p.2| ∂(π : Measure (ℝ × ℝ))) = r}

theorem realWassersteinOne_eq_lintegral_abs_tail_sub (P Q : ProbabilityMeasure ℝ) :
    realWassersteinOne P Q =
      ∫⁻ t, ENNReal.ofReal |(P : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t)| := by
  unfold realWassersteinOne
  apply le_antisymm
  · obtain ⟨h₁,h₂⟩ := realQuantileCoupling_marginals (P : Measure ℝ) (Q : Measure ℝ)
    exact sInf_le ⟨realQuantileCoupling (P : Measure ℝ) (Q : Measure ℝ),h₁,h₂,
      cost_realQuantileCoupling_eq_lintegral_abs_tail_sub (P : Measure ℝ) (Q : Measure ℝ)⟩
  · apply le_sInf
    rintro _ ⟨π,h₁,h₂,rfl⟩
    exact lintegral_abs_tail_sub_le_coupling_cost h₁ h₂

theorem realWassersteinOne_eq_ofReal_integral_abs_tail_sub (P Q : ProbabilityMeasure ℝ)
    (hI : Integrable (fun t ↦ (P : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t))) :
    realWassersteinOne P Q = ENNReal.ofReal
      (∫ t, |(P : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t)|) := by
  rw [realWassersteinOne_eq_lintegral_abs_tail_sub,
    ← ofReal_integral_eq_lintegral_ofReal hI.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]

theorem toReal_realWassersteinOne_eq_integral_abs_tail_sub (P Q : ProbabilityMeasure ℝ)
    (hI : Integrable (fun t ↦ (P : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t))) :
    (realWassersteinOne P Q).toReal = ∫ t, |(P : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t)| := by
  rw [realWassersteinOne_eq_ofReal_integral_abs_tail_sub P Q hI,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]

end NHBandPoisson
