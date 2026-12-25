module

public import NHBandPoisson.BulkGrowingSwitchEnergyTailCalibration
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Two scores with the same uniform limit agree on threshold
decisions, and joint threshold probabilities have an exact limit. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem measureReal_unitIntervalUniformReal_Iic (a : ℝ) :
    unitIntervalUniformReal.real (Iic a) = max 0 (min a 1) := by
  have he : Iic a ∩ Icc (0:ℝ) 1 = Icc 0 (min a 1) := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Icc,le_min_iff]
    tauto
  rw [measureReal_def,unitIntervalUniformReal,Measure.restrict_apply measurableSet_Iic,
    he,Real.volume_Icc,sub_zero]
  by_cases h : 0 ≤ min a 1
  · rw [ENNReal.toReal_ofReal h,max_eq_right h]
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h),ENNReal.toReal_zero,max_eq_left (le_of_not_ge h)]

theorem measure_poissonDiagonalSwitchEnergyTailProbabilityLimitLaw_eq_coord (v : Bool) (a : ℝ) :
    (poissonDiagonalSwitchEnergyTailProbabilityLimitLaw:Measure (Bool → ℝ)) {g | g v = a} = 0 := by
  let d (x : ℝ) (_ : Bool) := x
  have hd : Measurable d := (continuous_pi fun _ ↦ continuous_id).measurable
  have hSet : MeasurableSet {g : Bool → ℝ | g v = a} :=
    measurableSet_eq_fun (measurable_pi_apply v) measurable_const
  change (unitIntervalUniformReal.map d) {g | g v = a} = _
  rw [Measure.map_apply hd hSet]
  change unitIntervalUniformReal {a} = 0
  unfold unitIntervalUniformReal
  exact measure_singleton _

theorem tendsto_measureReal_diagonalSwitchEnergyTailProbability_both_le {ι : Type*} {l : Filter ι}
    {P : ι → ProbabilityMeasure (Bool → ℝ)}
    (h : Tendsto P l (𝓝 poissonDiagonalSwitchEnergyTailProbabilityLimitLaw))
    (v w : Bool) (a b : ℝ) :
    Tendsto (fun n ↦ (P n:Measure (Bool → ℝ)).real {g | g v ≤ a ∧ g w ≤ b}) l
      (𝓝 (max 0 (min (min a b) 1))) := by
  let Q := (poissonDiagonalSwitchEnergyTailProbabilityLimitLaw:Measure (Bool → ℝ))
  let V (g : Bool → ℝ) := g v
  let W (g : Bool → ℝ) := g w
  let S := V ⁻¹' Iic a
  let T := W ⁻¹' Iic b
  have hV : Continuous V := continuous_apply v
  have hW : Continuous W := continuous_apply w
  have hS : Q (frontier S) = 0 := by
    apply measure_mono_null (hV.frontier_preimage_subset (Iic a))
    rw [frontier_Iic]
    exact measure_poissonDiagonalSwitchEnergyTailProbabilityLimitLaw_eq_coord v a
  have hT : Q (frontier T) = 0 := by
    apply measure_mono_null (hW.frontier_preimage_subset (Iic b))
    rw [frontier_Iic]
    exact measure_poissonDiagonalSwitchEnergyTailProbabilityLimitLaw_eq_coord w b
  have hNull : Q (frontier (S ∩ T)) = 0 :=
    measure_mono_null ((frontier_inter_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right))
      (measure_union_null hS hT)
  have hConv := (ENNReal.tendsto_toReal (measure_ne_top Q (S ∩ T))).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hNull)
  have hMass : Q.real (S ∩ T) = max 0 (min (min a b) 1) := by
    let d (x : ℝ) (_ : Bool) := x
    have hd : Measurable d := (continuous_pi fun _ ↦ continuous_id).measurable
    have hM : MeasurableSet (S ∩ T) := (hV.measurable measurableSet_Iic).inter (hW.measurable measurableSet_Iic)
    have hPre : d ⁻¹' (S ∩ T) = Iic (min a b) := by
      ext t
      change (t ≤ a ∧ t ≤ b) ↔ t ≤ min a b
      rw [le_min_iff]
    change (unitIntervalUniformReal.map d).real (S ∩ T) = _
    rw [map_measureReal_apply hd hM,hPre,measureReal_unitIntervalUniformReal_Iic]
  change Tendsto _ l (𝓝 (Q.real (S ∩ T))) at hConv
  rw [hMass] at hConv
  exact hConv

theorem tendsto_measureReal_diagonalSwitchEnergyTailProbability_disagree {ι : Type*} {l : Filter ι}
    {P : ι → ProbabilityMeasure (Bool → ℝ)}
    (h : Tendsto P l (𝓝 poissonDiagonalSwitchEnergyTailProbabilityLimitLaw))
    (v w : Bool) (a : ℝ) :
    Tendsto (fun n ↦ (P n:Measure (Bool → ℝ)).real {g | ¬(g v ≤ a ↔ g w ≤ a)}) l (𝓝 0) := by
  let S := {g : Bool → ℝ | g v ≤ a}
  let T := {g : Bool → ℝ | g w ≤ a}
  let A := max 0 (min a 1)
  have hS : MeasurableSet S := measurableSet_le (measurable_pi_apply v) measurable_const
  have hT : MeasurableSet T := measurableSet_le (measurable_pi_apply w) measurable_const
  have hSConv : Tendsto (fun n ↦ (P n:Measure (Bool → ℝ)).real S) l (𝓝 A) := by
    simpa only [and_self,min_self,S,A] using tendsto_measureReal_diagonalSwitchEnergyTailProbability_both_le h v v a a
  have hTConv : Tendsto (fun n ↦ (P n:Measure (Bool → ℝ)).real T) l (𝓝 A) := by
    simpa only [and_self,min_self,T,A] using tendsto_measureReal_diagonalSwitchEnergyTailProbability_both_le h w w a a
  have hB : Tendsto (fun n ↦ (P n:Measure (Bool → ℝ)).real (S ∩ T)) l (𝓝 A) := by
    change Tendsto (fun n ↦ (P n:Measure (Bool → ℝ)).real {g | g v ≤ a ∧ g w ≤ a}) l (𝓝 A)
    simpa only [min_self,A] using tendsto_measureReal_diagonalSwitchEnergyTailProbability_both_le h v w a a
  have hUnion : {g : Bool → ℝ | ¬(g v ≤ a ↔ g w ≤ a)} = (S \ T) ∪ (T \ S) := by
    ext g
    change ¬(g v ≤ a ↔ g w ≤ a) ↔ (g v ≤ a ∧ ¬g w ≤ a) ∨ (g w ≤ a ∧ ¬g v ≤ a)
    tauto
  have hDis : Disjoint (S \ T) (T \ S) := disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2 h₂.1
  have hs : S \ T = S \ (S ∩ T) := by ext g; simp
  have ht : T \ S = T \ (S ∩ T) := by ext g; simp
  have h' := (hSConv.sub hB).add (hTConv.sub hB)
  simp only [sub_self,add_zero] at h'
  refine h'.congr fun n ↦ ?_
  rw [hUnion,measureReal_union hDis (hT.diff hS),hs,ht,
    measureReal_sdiff inter_subset_left (hS.inter hT),measureReal_sdiff inter_subset_right (hS.inter hT)]

end NHBandPoisson
