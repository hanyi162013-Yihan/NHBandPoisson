module

public import NHBandPoisson.PoissonSwitchBridgeMidpoint
public import NHBandPoisson.PoissonCountNormalizedSwitchBridgeEnergyMean
public import NHBandPoisson.UnitIntervalWeightedPathIntegral

/-! After conditioning on the independent bridge residual, each
energy level gives a quadratic equation for the Gaussian midpoint. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal

namespace NHBandPoisson

theorem unitIntervalPathEnergy_midpointTent_pos : 0 < unitIntervalPathEnergy unitIntervalBridgeMidpointTent := by
  let P := projIcc 0 1 (show (0:ℝ) ≤ 1 from zero_le_one)
  let F (x : ℝ) := (unitIntervalBridgeMidpointTent (P x))^2
  have hI : Integrable F unitIntervalUniformReal := by
    simpa only [F,P,pow_two] using
      integrable_unitIntervalPathProduct unitIntervalBridgeMidpointTent unitIntervalBridgeMidpointTent
  apply (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hI).mpr
  have hSub : Ioo (0:ℝ) 1 ⊆ support F := by
    intro t ht
    have hP : (P t:ℝ) = t := by
      change max 0 (min 1 t) = t
      rw [min_eq_right ht.2.le,max_eq_right ht.1.le]
    have hT : 0 < unitIntervalBridgeMidpointTent (P t) := by
      rw [unitIntervalBridgeMidpointTent_apply,hP]
      exact mul_pos (by norm_num) (lt_min_iff.mpr ⟨ht.1,sub_pos.mpr ht.2⟩)
    exact (pow_pos hT 2).ne'
  have hM : unitIntervalUniformReal (Ioo (0:ℝ) 1) = 1 := by
    rw [unitIntervalUniformReal,Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr Ioo_subset_Icc_self,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one]
  exact (show 0 < (1:ℝ≥0∞) by norm_num).trans_le (hM ▸ measure_mono (μ:=unitIntervalUniformReal) hSub)

theorem finite_unitIntervalPathEnergy_smul_level (f g : C(unitInterval, ℝ))
    (hg : 0 < unitIntervalPathEnergy g) (a : ℝ) :
    {u : ℝ | unitIntervalPathEnergy (f+u • g) = a}.Finite := by
  let S := {u : ℝ | unitIntervalPathEnergy (f+u • g) = a}
  let A := unitIntervalPathEnergy g
  let B := 2*unitIntervalPathProductIntegral f g
  rcases S.eq_empty_or_nonempty with h | ⟨x,hx⟩
  · change S.Finite
    rw [h]
    exact finite_empty
  · have hX : unitIntervalPathEnergy (f+x • g) = a := hx
    refine (finite_singleton x |>.insert (-B/A-x)).subset ?_
    intro y hy
    have hY : unitIntervalPathEnergy (f+y • g) = a := hy
    rw [unitIntervalPathEnergy_add_smul] at hX hY
    have hFac : (y-x)*(A*(y+x)+B) = 0 := by
      dsimp [A,B]
      linear_combination hY-hX
    rcases mul_eq_zero.mp hFac with h | h
    · exact mem_insert_of_mem _ (mem_singleton_iff.mpr (sub_eq_zero.mp h))
    · apply mem_insert_iff.mpr
      left
      have hDiv : y+x = -B/A := (eq_div_iff hg.ne').mpr (by linarith)
      linarith

namespace PlanarPoissonSample

set_option maxHeartbeats 10000000 in
theorem measure_poissonSwitchBrownianBridgeEnergy_singleton (a : ℝ) :
    ((poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ)).map unitIntervalPathEnergy) {a} = 0 := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let U (f : C(unitInterval, ℝ)) := f unitIntervalBridgeMidpoint
  let R := unitIntervalBridgeMidpointResidual
  let G := gaussianReal 0 (poissonSwitchVarianceRate/4).toNNReal
  let Q := μ.map R
  let K (p : ℝ × C(unitInterval, ℝ)) := unitIntervalPathEnergy (p.2+p.1 • unitIntervalBridgeMidpointTent)
  let P (f : C(unitInterval, ℝ)) := (U f,R f)
  have hU : Measurable U := ContinuousMap.measurable_eval _
  have hR : Measurable R := continuous_unitIntervalBridgeMidpointResidual.measurable
  have hK : Continuous K := continuous_unitIntervalPathEnergy.comp
    (continuous_snd.add (continuous_fst.smul continuous_const))
  have hP : Measurable P := hU.prodMk hR
  have hm : μ.map U = G := poissonSwitchBrownianBridgePathLaw_map_midpoint
  have hProd : μ.map P = G.prod Q := by
    rw [← hm]
    exact indepFun_poissonSwitchBrownianBridgeMidpoint_residual.map_prod_eq_prod_map_map
      hU.aemeasurable hR.aemeasurable
  have he : K ∘ P = unitIntervalPathEnergy :=
    funext fun f ↦ congrArg unitIntervalPathEnergy (unitIntervalBridgeMidpointResidual_add f)
  change (μ.map unitIntervalPathEnergy) {a} = 0
  rw [← he,← Measure.map_map hK.measurable hP,hProd,Measure.map_apply hK.measurable (measurableSet_singleton a),
    Measure.prod_apply_symm (hK.measurable (measurableSet_singleton a))]
  have hG : NullSingletonClass G :=
    nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr (div_pos poissonSwitchVarianceRate_pos (by norm_num))).ne'
  have hF (f : C(unitInterval, ℝ)) : G ((fun u ↦ (u,f)) ⁻¹' (K ⁻¹' {a})) = 0 :=
    (finite_unitIntervalPathEnergy_smul_level f _ unitIntervalPathEnergy_midpointTent_pos a).countable.measure_zero G
  simp_rw [hF,lintegral_zero]

theorem measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton (a : ℝ) :
    (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ) {a} = 0 := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let E := unitIntervalPathEnergy
  let c := (Real.sqrt (4/Real.pi))⁻¹
  let S (f : C(unitInterval, ℝ)) := c • f
  have hc : c^2 ≠ 0 := pow_ne_zero _ (by unfold c; positivity)
  have hS : Measurable S := (show Continuous S from continuous_id.const_smul c).measurable
  have hE : Measurable E := continuous_unitIntervalPathEnergy.measurable
  change ((μ.map S).map E) {a} = 0
  rw [Measure.map_map hE hS,Measure.map_apply (hE.comp hS) (measurableSet_singleton a)]
  have he : (E ∘ S) ⁻¹' {a} = E ⁻¹' {a/c^2} := by
    ext f
    change unitIntervalPathEnergy (c • f) = a ↔ E f = a/c^2
    rw [unitIntervalPathEnergy_smul,eq_div_iff hc,mul_comm (c^2)]
  rw [he,← Measure.map_apply hE (measurableSet_singleton (a/c^2))]
  exact measure_poissonSwitchBrownianBridgeEnergy_singleton _

end PlanarPoissonSample

end NHBandPoisson
