module

public import NHBandPoisson.SphericalParticipationExtremeJointLaw

/-! The participation fluctuation and the largest coordinate have
independent Gaussian and Gumbel limits. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem tendsto_real_prod_dist_far {Ω : ℕ → Type*} {X Y : Type*}
    [∀ n, MeasurableSpace (Ω n)] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    {F G : ∀ n, Ω n → X × Y} {ε : ℝ}
    (hF : Tendsto (fun n ↦ (μ n).real {x | ε < dist (F n x).1 (G n x).1}) atTop (𝓝 0))
    (hG : Tendsto (fun n ↦ (μ n).real {x | ε < dist (F n x).2 (G n x).2}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μ n).real {x | ε < dist (F n x) (G n x)}) atTop (𝓝 0) := by
  have hSum := hF.add hG
  rw [zero_add] at hSum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
  have hUnion : {x | ε < dist (F n x) (G n x)} =
      {x | ε < dist (F n x).1 (G n x).1} ∪ {x | ε < dist (F n x).2 (G n x).2} := by
    ext x
    simp only [mem_ofPred_eq, mem_union, Prod.dist_eq, lt_max_iff]
  rw [hUnion]
  exact measureReal_union_le _ _

theorem tendsto_real_exponentialMaximum_le_splitThreshold :
    Tendsto (fun W : ℕ ↦ (unitExpSample W).real
      {x | finiteRealMaximum W x ≤ exponentialSplitThreshold W}) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb ↦ Eventually.of_forall fun _ ↦ hb.trans_le measureReal_nonneg, ?_⟩
  intro b hb
  obtain ⟨a, ha⟩ := (tendsto_standardGumbelCDF_atBot.eventually (gt_mem_nhds (half_pos hb))).exists
  have hA : (standardGumbelLaw : Measure ℝ).real (Iic a) < b := by
    rw [real_standardGumbelLaw_Iic, ← standardGumbelCDF_apply]
    exact ha.trans (half_lt_self hb)
  filter_upwards [tendsto_exponentialSplitThreshold_sub_log_lt a,
    (tendsto_real_centeredExponentialMaximumLaw_Iic a).eventually (gt_mem_nhds hA)] with W hW hB
  have hM : (centeredExponentialMaximumLaw W : Measure ℝ).real (Iic a) =
      (unitExpSample W).real (centeredExponentialMaximum W ⁻¹' Iic a) :=
    map_measureReal_apply (measurable_centeredExponentialMaximum W) measurableSet_Iic
  rw [hM] at hB
  exact (measureReal_mono (fun x hx ↦ show centeredExponentialMaximum W x ≤ a from
    (sub_le_sub_right (show finiteRealMaximum W x ≤ exponentialSplitThreshold W from hx) _).trans hW.le)
      (measure_ne_top (unitExpSample W) _)).trans_lt hB

theorem centeredExponentialMaximum_merge_of_lt {W : ℕ} (hW : 0 < W) {t : ℝ}
    (z : (Fin W → ℝ) × (Fin W → ℝ)) (hLow : ∀ j, z.1 j ≤ t) (hHigh : t < finiteRealMaximum W z.2) :
    centeredExponentialMaximum W (mergeExponentialSample W t z) = centeredExponentialMaximum W z.2 := by
  let M := finiteRealMaximum W z.2
  let V := mergeExponentialSample W t z
  have hTop : finiteRealMaximum W V ≤ M := by
    apply (finiteRealMaximum_le_iff hW _ _).mpr
    intro j
    by_cases h : z.2 j ≤ t
    · exact (show V j = z.1 j by simp [V, mergeExponentialSample, mergeOnSet, h]) ▸ (hLow j).trans hHigh.le
    · exact (show V j = z.2 j by simp [V, mergeExponentialSample, mergeOnSet, h]) ▸
        (finiteRealMaximum_le_iff hW _ M).mp le_rfl j
  have hBottom : M ≤ finiteRealMaximum W V := by
    have hJ : ∃ j, t < z.2 j := by
      by_contra! hn
      exact hHigh.not_ge ((finiteRealMaximum_le_iff hW _ _).mpr hn)
    obtain ⟨j, hj⟩ := hJ
    have hVj : V j = z.2 j := by simp [V, mergeExponentialSample, mergeOnSet, hj.not_ge]
    have hLt : t < finiteRealMaximum W V := hj.trans_le (hVj ▸ (finiteRealMaximum_le_iff hW _ _).mp le_rfl j)
    apply (finiteRealMaximum_le_iff hW _ _).mpr
    intro i
    by_cases h : z.2 i ≤ t
    · exact h.trans hLt.le
    · have hVi : V i = z.2 i := by simp [V, mergeExponentialSample, mergeOnSet, h]
      exact hVi ▸ (finiteRealMaximum_le_iff hW _ _).mp le_rfl i
  change finiteRealMaximum W V - Real.log W = M - Real.log W
  rw [le_antisymm hTop hBottom]

theorem tendsto_real_splitMaximum_far (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun W : ℕ ↦ (exponentialSplitLaw W).real {z |
      ε < dist (centeredExponentialMaximum W z.2)
        (centeredExponentialMaximum W (mergeExponentialSample W (exponentialSplitThreshold W) z))}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_real_exponentialMaximum_le_splitThreshold (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with W hW
  let A := {x : Fin W → ℝ | finiteRealMaximum W x ≤ exponentialSplitThreshold W}
  have hA : MeasurableSet A := measurableSet_le (continuous_finiteRealMaximum W).measurable measurable_const
  let _ := isProbabilityMeasure_lowerExponentialSample W (exponentialSplitThreshold_pos W)
  have hS : MeasurePreserving Prod.snd (exponentialSplitLaw W) (unitExpSample W) := measurePreserving_snd
  have hCover : ∀ᵐ z ∂exponentialSplitLaw W,
      ε < dist (centeredExponentialMaximum W z.2)
        (centeredExponentialMaximum W (mergeExponentialSample W (exponentialSplitThreshold W) z)) → z.2 ∈ A := by
    filter_upwards [ae_exponentialSplitLaw_bounds W] with z hz hFar
    by_contra hn
    have hEq := centeredExponentialMaximum_merge_of_lt (show 0 < W from hW) z
      (fun j ↦ (hz.1 j).2) (lt_of_not_ge (show ¬finiteRealMaximum W z.2 ≤ exponentialSplitThreshold W from hn))
    rw [hEq, dist_self] at hFar
    exact hε.not_gt hFar
  have hB := ENNReal.toReal_mono (measure_ne_top (exponentialSplitLaw W) _)
    (measure_mono_ae hCover)
  exact hB.trans_eq (congrArg ENNReal.toReal (hS.measure_preimage hA.nullMeasurableSet))

def participationMaximumLimitLaw : ProbabilityMeasure (ℝ × ℝ) :=
  participationGaussianLaw.prod standardGumbelLaw

def exponentialParticipationMaximumLaw (W : ℕ) : ProbabilityMeasure (ℝ × ℝ) :=
  observationLaw (unitExpSample W) ((continuous_exponentialParticipationLinearFluctuation W).measurable.prodMk
    (measurable_centeredExponentialMaximum W))

set_option maxHeartbeats 1000000 in
theorem tendsto_exponentialParticipationMaximumLaw :
    Tendsto exponentialParticipationMaximumLaw atTop (𝓝 participationMaximumLimitLaw) := by
  let μ := exponentialSplitLaw
  let C (W : ℕ) := mergeExponentialSample W (exponentialSplitThreshold W)
  let F (W : ℕ) := exponentialParticipationLinearFluctuation W
  let E (W : ℕ) := centeredExponentialMaximum W
  have hC W : Measurable (C W) := measurable_mergeExponentialSample W _
  have hF W : Measurable (F W) := (continuous_exponentialParticipationLinearFluctuation W).measurable
  have hE W : Measurable (E W) := measurable_centeredExponentialMaximum W
  let R (W : ℕ) (z : (Fin W → ℝ) × (Fin W → ℝ)) := (F W z.1, E W z.2)
  let V (W : ℕ) (z : (Fin W → ℝ) × (Fin W → ℝ)) := (F W (C W z), E W (C W z))
  have hR W : Measurable (R W) := ((hF W).comp measurable_fst).prodMk ((hE W).comp measurable_snd)
  have hV W : Measurable (V W) := ((hF W).prodMk (hE W)).comp (hC W)
  have hCLTLaw W : observationLaw (μ W) ((hF W).comp (hC W)) = exponentialParticipationLinearFluctuationLaw W := by
    apply ProbabilityMeasure.toMeasure_injective
    change (μ W).map (F W ∘ C W) = (unitExpSample W).map (F W)
    rw [← Measure.map_map (hF W) (hC W), (measurePreserving_split_exponentialSample W).map_eq]
  have hLow := tendsto_observationLaw_of_dist_tendsto_zero μ
    (fun W ↦ (hF W).comp (hC W)) (fun W ↦ (hF W).comp measurable_fst)
    (show Tendsto (fun W ↦ observationLaw (μ W) ((hF W).comp (hC W))) atTop (𝓝 participationGaussianLaw) by
      simpa only [hCLTLaw] using tendsto_exponentialParticipationLinearFluctuationLaw)
    tendsto_real_splitParticipationFluctuation_far
  let L (W : ℕ) : ProbabilityMeasure (Fin W → ℝ) :=
    ⟨lowerExponentialSample W (exponentialSplitThreshold W),
      isProbabilityMeasure_lowerExponentialSample W (exponentialSplitThreshold_pos W)⟩
  let P (W : ℕ) := observationLaw (L W : Measure (Fin W → ℝ)) (hF W)
  have hLowLaw W : observationLaw (μ W) ((hF W).comp measurable_fst) = P W := by
    let _ := isProbabilityMeasure_lowerExponentialSample W (exponentialSplitThreshold_pos W)
    have hMP : MeasurePreserving Prod.fst (μ W) (L W : Measure (Fin W → ℝ)) := measurePreserving_fst
    apply ProbabilityMeasure.toMeasure_injective
    change (μ W).map (F W ∘ Prod.fst) = (L W : Measure (Fin W → ℝ)).map (F W)
    rw [← Measure.map_map (hF W) measurable_fst, hMP.map_eq]
  have hPLimit : Tendsto P atTop (𝓝 participationGaussianLaw) := by simpa only [hLowLaw] using hLow
  have hRMap W : observationLaw (μ W) (hR W) = (P W).prod (centeredExponentialMaximumLaw W) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((L W : Measure (Fin W → ℝ)).prod (unitExpSample W)).map (Prod.map (F W) (E W)) =
      (((L W : Measure (Fin W → ℝ)).map (F W)).prod ((unitExpSample W).map (E W)))
    rw [Measure.map_prod_map _ _ (hF W) (hE W)]
  have hRWeak : Tendsto (fun W ↦ observationLaw (μ W) (hR W)) atTop (𝓝 participationMaximumLimitLaw) := by
    simp_rw [hRMap]
    exact (ProbabilityMeasure.continuous_prod.tendsto _).comp
      (hPLimit.prodMk_nhds tendsto_centeredExponentialMaximumLaw)
  have hClose (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun W ↦ (μ W).real {z | ε < dist (R W z) (V W z)}) atTop (𝓝 0) :=
    tendsto_real_prod_dist_far μ (by simpa only [R, V, C, dist_comm] using
      tendsto_real_splitParticipationFluctuation_far ε hε) (tendsto_real_splitMaximum_far ε hε)
  have h := tendsto_observationLaw_of_dist_tendsto_zero μ hR hV hRWeak hClose
  have hVMap W : observationLaw (μ W) (hV W) = exponentialParticipationMaximumLaw W := by
    apply ProbabilityMeasure.toMeasure_injective
    change (μ W).map ((fun x ↦ (F W x, E W x)) ∘ C W) =
      (unitExpSample W).map (fun x ↦ (F W x, E W x))
    rw [← Measure.map_map ((hF W).prodMk (hE W)) (hC W), (measurePreserving_split_exponentialSample W).map_eq]
  simpa only [hVMap] using h

def sphericalParticipationMaximum (W : ℕ) (u : Fin W → ℝ) : ℝ × ℝ :=
  (sphericalParticipationFluctuation W u, centeredSphericalMaximum W u)

theorem measurable_sphericalParticipationMaximum (W : ℕ) : Measurable (sphericalParticipationMaximum W) :=
  (continuous_sphericalParticipationFluctuation W).measurable.prodMk (measurable_centeredSphericalMaximum W)

def sphericalParticipationMaximumLaw (W : ℕ) : ProbabilityMeasure (ℝ × ℝ) :=
  observationLaw (sphericalCoordinateShareLaw W) (measurable_sphericalParticipationMaximum W)

theorem tendsto_sphericalParticipationMaximumLaw :
    Tendsto sphericalParticipationMaximumLaw atTop (𝓝 participationMaximumLimitLaw) := by
  let F (W : ℕ) (x : Fin W → ℝ) :=
    (exponentialParticipationLinearFluctuation W x, centeredExponentialMaximum W x)
  let G (W : ℕ) := sphericalParticipationMaximum W ∘ normalizeCoordinateWeights
  have hF W : Measurable (F W) := (continuous_exponentialParticipationLinearFluctuation W).measurable.prodMk
    (measurable_centeredExponentialMaximum W)
  have hG W : Measurable (G W) :=
    (measurable_sphericalParticipationMaximum W).comp (measurable_normalizeCoordinateWeights W)
  have hClose (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun W ↦ (unitExpSample W).real {x | ε < dist (F W x) (G W x)}) atTop (𝓝 0) :=
    tendsto_real_prod_dist_far unitExpSample (tendsto_real_participationLinearizationError ε hε)
      (tendsto_real_sphericalMaximumNormalizationError ε hε)
  have h := tendsto_observationLaw_of_dist_tendsto_zero unitExpSample hF hG
    tendsto_exponentialParticipationMaximumLaw hClose
  have hMap W : observationLaw (unitExpSample W) (hG W) = sphericalParticipationMaximumLaw W := by
    apply ProbabilityMeasure.toMeasure_injective
    change (unitExpSample W).map (sphericalParticipationMaximum W ∘ normalizeCoordinateWeights) =
      (sphericalCoordinateShareLaw W).map (sphericalParticipationMaximum W)
    rw [← Measure.map_map (measurable_sphericalParticipationMaximum W)
      (measurable_normalizeCoordinateWeights W), sphericalCoordinateShareLaw_eq_map_unitExpSample]
  simpa only [hMap] using h

end NHBandPoisson
