module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The generalized inverse of a real probability CDF sends uniform
levels to that law, including when the law has atoms. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

def realProbabilityQuantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0:ℝ) 1 then sInf {x : ℝ | u ≤ cdf μ x} else 0

theorem realProbabilityQuantile_le_iff (μ : Measure ℝ) {u t : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    realProbabilityQuantile μ u ≤ t ↔ u ≤ cdf μ t := by
  let A : Set ℝ := {x : ℝ | u ≤ cdf μ x}
  have hA : A.Nonempty := by
    obtain ⟨x,hx⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hu.2)).exists
    exact ⟨x,hx.le⟩
  have hB : BddBelow A := by
    obtain ⟨x,hx⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hu.1)).exists
    refine ⟨x,fun y hy ↦ le_of_not_gt fun h ↦ ?_⟩
    exact hx.not_ge ((show u ≤ cdf μ y from hy).trans (monotone_cdf μ h.le))
  rw [realProbabilityQuantile,if_pos hu]
  change sInf A ≤ t ↔ _
  refine ⟨fun h ↦ ?_,fun h ↦ csInf_le hB h⟩
  have hRight : Tendsto (cdf μ) (𝓝[>] t) (𝓝 (cdf μ t)) :=
    ((cdf μ).right_continuous t).mono Ioi_subset_Ici_self
  refine ge_of_tendsto hRight ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  obtain ⟨y,hy,hyx⟩ := (csInf_lt_iff hB hA).mp (h.trans_lt (show t < x from hx))
  exact (show u ≤ cdf μ y from hy).trans (monotone_cdf μ hyx.le)

theorem realProbabilityQuantile_gt_iff (μ : Measure ℝ) {u t : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    t < realProbabilityQuantile μ u ↔ cdf μ t < u := by
  rw [← not_le,realProbabilityQuantile_le_iff μ hu,not_le]

theorem measurable_realProbabilityQuantile (μ : Measure ℝ) : Measurable (realProbabilityQuantile μ) := by
  refine measurable_of_Iic fun t ↦ ?_
  have he : realProbabilityQuantile μ ⁻¹' Iic t =
      (Ioo (0:ℝ) 1 ∩ Iic (cdf μ t)) ∪
        ((Ioo (0:ℝ) 1)ᶜ ∩ if 0 ≤ t then univ else ∅) := by
    ext u
    change realProbabilityQuantile μ u ≤ t ↔
      (u ∈ Ioo (0:ℝ) 1 ∧ u ≤ cdf μ t) ∨
        (u ∉ Ioo (0:ℝ) 1 ∧ u ∈ (if 0 ≤ t then univ else ∅))
    by_cases hu : u ∈ Ioo (0:ℝ) 1
    · simp [hu,realProbabilityQuantile_le_iff μ hu]
    · by_cases ht : 0 ≤ t <;> simp [realProbabilityQuantile,hu,ht]
  rw [he]
  apply (measurableSet_Ioo.inter measurableSet_Iic).union
  apply measurableSet_Ioo.compl.inter
  split_ifs
  · exact MeasurableSet.univ
  · exact MeasurableSet.empty

def uniformUnitLevelMeasure : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

instance isProbabilityMeasure_uniformUnitLevelMeasure : IsProbabilityMeasure uniformUnitLevelMeasure :=
  ⟨by rw [uniformUnitLevelMeasure,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one]⟩

theorem ae_mem_Ioo_uniformUnitLevelMeasure :
    ∀ᵐ u ∂uniformUnitLevelMeasure, u ∈ Ioo (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

theorem uniformUnitLevelMeasure_Iic {t : ℝ} (h₁ : t ≤ 1) :
    uniformUnitLevelMeasure (Iic t) = ENNReal.ofReal t := by
  rw [uniformUnitLevelMeasure,Measure.restrict_apply measurableSet_Iic]
  have hL : Ioo (0:ℝ) t ⊆ Iic t ∩ Ioo 0 1 := fun u hu ↦ ⟨hu.2.le,hu.1,hu.2.trans_le h₁⟩
  have hU : Iic t ∩ Ioo (0:ℝ) 1 ⊆ Ioc 0 t := fun u hu ↦ ⟨hu.2.1,hu.1⟩
  refine le_antisymm ?_ ?_
  · exact (measure_mono hU).trans_eq (by rw [Real.volume_Ioc,sub_zero])
  · exact (by rw [Real.volume_Ioo,sub_zero] : ENNReal.ofReal t = volume (Ioo (0:ℝ) t)) |>.le.trans
      (measure_mono hL)

theorem map_realProbabilityQuantile_uniformUnitLevelMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    uniformUnitLevelMeasure.map (realProbabilityQuantile μ) = μ := by
  have hM := measurable_realProbabilityQuantile μ
  haveI : IsProbabilityMeasure (uniformUnitLevelMeasure.map (realProbabilityQuantile μ)) :=
    ⟨by rw [Measure.map_apply hM MeasurableSet.univ,preimage_univ,measure_univ]⟩
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hM measurableSet_Iic,← ofReal_cdf μ t,
    ← uniformUnitLevelMeasure_Iic (cdf_le_one μ t)]
  apply measure_congr
  filter_upwards [ae_mem_Ioo_uniformUnitLevelMeasure] with u hu
  exact propext (realProbabilityQuantile_le_iff μ hu)

end NHBandPoisson
