module

public import NHBandPoisson.UniformRealDistributionConvergence
public import NHBandPoisson.UnitIntervalInverseDiscrepancyLaw

/-! Evaluating a continuous distribution function at its own
random variable gives the uniform probability law. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem measure_map_cdf_eq_unitIntervalUniformReal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hNull : ∀ x, μ {x} = 0) :
    μ.map (cdf μ) = unitIntervalUniformReal := by
  let F := cdf μ
  have hF : Continuous F := continuous_cdf_of_singletons_null μ hNull
  have hP : IsProbabilityMeasure (μ.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.measurable.aemeasurable).mpr inferInstance
  apply Measure.ext_of_Iic
  intro u
  have hUniform : unitIntervalUniformReal (Iic u) = ENNReal.ofReal (min u 1) := by
    have he : Iic u ∩ Icc (0:ℝ) 1 = Icc 0 (min u 1) := by
      ext x
      simp only [mem_inter_iff,mem_Iic,mem_Icc,le_min_iff]
      tauto
    rw [unitIntervalUniformReal,Measure.restrict_apply measurableSet_Iic,he,Real.volume_Icc,sub_zero]
  rw [hUniform,Measure.map_apply hF.measurable measurableSet_Iic]
  let S := F ⁻¹' Iic u
  change μ S = ENNReal.ofReal (min u 1)
  by_cases hu : u < 1
  · rw [min_eq_left hu.le]
    by_cases hS : S.Nonempty
    · have hClosed : IsClosed S := isClosed_Iic.preimage hF
      obtain ⟨b,hb⟩ := ((tendsto_order.mp (tendsto_cdf_atTop μ)).1 u hu).exists
      have hBdd : BddAbove S := ⟨b,fun y hy ↦ by
        change F y ≤ u at hy
        by_contra hn
        exact hb.not_ge (((monotone_cdf μ) (le_of_not_ge hn)).trans hy)⟩
      let s := sSup S
      have hs : s ∈ S := hClosed.csSup_mem hS hBdd
      have hSu : F s ≤ u := hs
      have hEq : F s = u := by
        refine le_antisymm hSu ?_
        by_contra hlt
        have hNear : ∀ᶠ t in 𝓝[>] s, F t < u :=
          (hF.continuousAt.eventually (gt_mem_nhds (lt_of_not_ge hlt))).filter_mono nhdsWithin_le_nhds
        obtain ⟨t,ht,ht'⟩ := (hNear.and (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] s, t ∈ Ioi s)).exists
        have htS : t ∈ S := ht.le
        exact (show s < t from ht').not_ge (le_csSup hBdd htS)
      have he : S = Iic s := by
        ext y
        constructor
        · exact fun hy ↦ le_csSup hBdd hy
        · intro hy
          exact ((monotone_cdf μ) (show y ≤ s from hy)).trans hSu
      rw [he,← ofReal_cdf μ s,hEq]
    · have hu' : u ≤ 0 := by
        by_contra h
        obtain ⟨x,hx⟩ := ((tendsto_order.mp (tendsto_cdf_atBot μ)).2 u (lt_of_not_ge h)).exists
        exact hS ⟨x,hx.le⟩
      rw [Set.not_nonempty_iff_eq_empty.mp hS,measure_empty,ENNReal.ofReal_eq_zero.mpr hu']
  · rw [min_eq_right (le_of_not_gt hu),ENNReal.ofReal_one]
    have he : S = univ := eq_univ_of_forall fun x ↦
      (cdf_le_one μ x).trans (le_of_not_gt hu)
    rw [he,measure_univ]

theorem measureReal_Ioi_eq_one_sub_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    μ.real (Ioi t) = 1-cdf μ t := by
  have h := measureReal_add_measureReal_compl (μ:=μ) (measurableSet_Iic (a:=t))
  have hu : μ.real univ = 1 := by rw [measureReal_def,measure_univ,ENNReal.toReal_one]
  rw [compl_Iic,hu] at h
  rw [cdf_eq_real]
  linarith

theorem measure_map_tail_eq_unitIntervalUniformReal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hNull : ∀ x, μ {x} = 0) :
    μ.map (fun t ↦ μ.real (Ioi t)) = unitIntervalUniformReal := by
  let F := cdf μ
  let R (x : ℝ) := 1-x
  have hF : Continuous F := continuous_cdf_of_singletons_null μ hNull
  have hR : Measurable R := measurable_const.sub measurable_id
  have hComp : (fun t ↦ μ.real (Ioi t)) = R ∘ F :=
    funext (measureReal_Ioi_eq_one_sub_cdf μ)
  rw [hComp,← Measure.map_map hR hF.measurable,measure_map_cdf_eq_unitIntervalUniformReal μ hNull]
  have hP : IsProbabilityMeasure (unitIntervalUniformReal.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  apply Measure.ext_of_Iic
  intro y
  rw [Measure.map_apply hR measurableSet_Iic]
  have hPre : R ⁻¹' Iic y = Ici (1-y) := by
    ext x
    change 1-x ≤ y ↔ 1-y ≤ x
    constructor <;> intro h <;> linarith
  rw [hPre,unitIntervalUniformReal,Measure.restrict_apply measurableSet_Ici,Measure.restrict_apply measurableSet_Iic]
  have hL : Ici (1-y) ∩ Icc (0:ℝ) 1 = Icc (max 0 (1-y)) 1 := by
    ext x
    simp only [mem_inter_iff,mem_Ici,mem_Icc,max_le_iff]
    tauto
  have hU : Iic y ∩ Icc (0:ℝ) 1 = Icc 0 (min y 1) := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Icc,le_min_iff]
    tauto
  rw [hL,hU,Real.volume_Icc,Real.volume_Icc,sub_zero]
  congr 1
  rcases le_total y 1 with h | h
  · rw [max_eq_right (sub_nonneg.mpr h),min_eq_left h]
    ring
  · rw [max_eq_left (sub_nonpos.mpr h),min_eq_right h,sub_zero]

end NHBandPoisson
