module

public import NHBandPoisson.PoissonSwitchBridgeEnergyPartialSumSmoothDensity
public import NHBandPoisson.SwitchBridgeEnergyOmittedAndGaussianAbsoluteMoments
public import NHBandPoisson.ShiftedTailMatchingMoments

/-! The Gaussian remainder matches the linear and quadratic terms
in the tail expansion, leaving a threshold-uniform cubic error. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Interval Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem measureReal_map_pos_mul_Ioi {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {F : Ω → ℝ} (hF : Measurable F) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (μ.map (fun f ↦ c*F f)).real (Ioi x) = (μ.map F).real (Ioi (x/c)) := by
  rw [measureReal_def, measureReal_def, Measure.map_apply (hF.const_mul c) measurableSet_Ioi,
    Measure.map_apply hF measurableSet_Ioi]
  congr 2
  ext f
  change x < c*F f ↔ x/c < F f
  rw [div_lt_iff₀ hc, mul_comm (F f)]

theorem measureReal_switchBridgeEnergyWithRemainder_pair_eq_shifted_integrals (N : ℕ)
    (R : ProbabilityMeasure ℝ) (x : ℝ) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let ν := (R : Measure ℝ)
    let c := (4/Real.pi)⁻¹
    let X := poissonSwitchBridgeEnergyPartialSum N
    let A := μ.map X
    let s := x/c
    (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) =
      (∫ f, A.real (Ioi (s-(unitIntervalPathEnergy f-X f))) ∂μ) ∧
    (poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N R : Measure ℝ).real (Ioi x) =
      (∫ y, A.real (Ioi (s-y)) ∂ν) := by
  intro μ ν c X A s
  let E := unitIntervalPathEnergy
  let Y (f : C(unitInterval, ℝ)) := E f-X f
  let F (y : ℝ) := A.real (Ioi (s-y))
  have hc : 0 < c := by unfold c; positivity
  have hX : Measurable X := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable
  have hE : Measurable E := continuous_unitIntervalPathEnergy.measurable
  have hY : Measurable Y := hE.sub hX
  have hIndY : IndepFun X Y μ := indepFun_poissonSwitchBridgeEnergyPartialSum_remainder N
  have hQ : (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) =
      ∫ f, F (Y f) ∂μ := by
    have hMap : (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ) =
        μ.map (fun f ↦ c*E f) := congrArg ProbabilityMeasure.toMeasure
          poissonCountNormalizedSwitchBridgeEnergyLimitLaw_eq_scaledPathEnergy
    rw [hMap, measureReal_map_pos_mul_Ioi μ hE hc x]
    have he : (fun f ↦ X f+Y f) = E := by funext f; unfold Y; ring
    have hh := measureReal_map_add_Ioi_of_indepFun hX hY hIndY s
    rw [he] at hh
    exact hh
  have hP : (poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N R : Measure ℝ).real (Ioi x) =
      ∫ y, F y ∂ν := by
    let X' (p : C(unitInterval, ℝ) × ℝ) := X p.1
    let Y' (p : C(unitInterval, ℝ) × ℝ) := p.2
    have hX' : Measurable X' := hX.comp measurable_fst
    have hY' : Measurable Y' := measurable_snd
    have hInd : IndepFun X' Y' (μ.prod ν) := indepFun_prod hX measurable_id
    change ((μ.prod ν).map (fun p ↦ c*(X' p+Y' p))).real (Ioi x) = _
    rw [measureReal_map_pos_mul_Ioi (μ.prod ν) (F := fun p ↦ X' p+Y' p) (hX'.add hY') hc x,
      measureReal_map_add_Ioi_of_indepFun hX' hY' hInd s]
    have hMap : (μ.prod ν).map X' = A := by
      change (μ.prod ν).map (X ∘ Prod.fst) = μ.map X
      have hπ : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
      rw [← Measure.map_map hX measurable_fst, hπ.map_eq]
    rw [hMap]
    change (∫ p, F p.2 ∂μ.prod ν) = ∫ y, F y ∂ν
    rw [integral_fun_snd (μ := μ) (ν := ν) F, probReal_univ, one_smul]
  exact ⟨hQ,hP⟩

theorem measureReal_switchBridgeEnergy_momentMatched_pair_eq_shifted_integrals (N : ℕ) (x : ℝ) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let ν := (poissonSwitchBridgeEnergyGaussianRemainderLaw N : Measure ℝ)
    let c := (4/Real.pi)⁻¹
    let X := poissonSwitchBridgeEnergyPartialSum N
    let A := μ.map X
    let s := x/c
    (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) =
      (∫ f, A.real (Ioi (s-(unitIntervalPathEnergy f-X f))) ∂μ) ∧
    (poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N : Measure ℝ).real (Ioi x) =
      (∫ y, A.real (Ioi (s-y)) ∂ν) := by
  exact measureReal_switchBridgeEnergyWithRemainder_pair_eq_shifted_integrals N
    (poissonSwitchBridgeEnergyGaussianRemainderLaw N) x

set_option maxHeartbeats 2500000 in
theorem exists_abs_measureReal_switchBridgeEnergy_momentMatched_tail_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 6 ≤ N → ∀ x : ℝ,
      |(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
        (poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N : Measure ℝ).real (Ioi x)| ≤
        C * poissonSwitchBridgeEnergyOmittedVariance N * Real.sqrt (poissonSwitchBridgeEnergyOmittedVariance N) := by
  obtain ⟨K,hK,hDensity⟩ := exists_smooth_density_poissonSwitchBridgeEnergyPartialSum
  let K₄ := poissonSwitchBridgeEnergyRemainderFourthMomentBound
  have hK₄ : 0 ≤ K₄ := (by norm_num : (0:ℝ) ≤ 12).trans (le_max_left _ _)
  refine ⟨K*((K₄+1)/2+2), by positivity, fun N hn x ↦ ?_⟩
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let ν := (poissonSwitchBridgeEnergyGaussianRemainderLaw N : Measure ℝ)
  let c := (4/Real.pi)⁻¹
  let X := poissonSwitchBridgeEnergyPartialSum N
  let E := unitIntervalPathEnergy
  let Y (f : C(unitInterval, ℝ)) := E f-X f
  let A := μ.map X
  let m := poissonSwitchBridgeEnergyOmittedMean N
  let V := poissonSwitchBridgeEnergyOmittedVariance N
  let s := x/c
  have hX : Measurable X := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable
  have hE : Measurable E := continuous_unitIntervalPathEnergy.measurable
  have hY : Measurable Y := hE.sub hX
  have hA : IsProbabilityMeasure A :=
    ⟨by unfold A; rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  obtain ⟨g,D,hD,hLip,hTail⟩ := hDensity N hn
  obtain ⟨hY₂,hVarY⟩ := memLp_two_and_variance_poissonSwitchBridgeEnergy_remainder N
  obtain ⟨hY₃,hYB⟩ := integrable_and_integral_abs_cube_poissonSwitchBridgeEnergy_centered_remainder_le N
  obtain ⟨hν₃,hνB⟩ := integrable_and_integral_abs_cube_poissonSwitchBridgeEnergy_centred_gaussian_le N
  have hMeanY : (∫ f, Y f ∂μ) = m := integral_poissonSwitchBridgeEnergy_remainder_eq_omittedMean N
  have hν₂ : MemLp (id : ℝ → ℝ) 2 ν := memLp_id_gaussianReal 2
  have hMeanν : (∫ y, id y ∂ν) = m := integral_id_gaussianReal
  have hVarν : variance (id : ℝ → ℝ) ν = V := by
    change variance id (gaussianReal m V.toNNReal) = _
    rw [variance_id_gaussianReal, Real.coe_toNNReal _ (poissonSwitchBridgeEnergyOmittedVariance_nonneg N)]
  have hUpper := abs_integral_shifted_tail_sub_quadratic_le hK hD hLip hTail hY hY₂ hMeanY hVarY hY₃ s
  have hLower := abs_integral_shifted_tail_sub_quadratic_le hK hD hLip hTail
    (μ := ν) (Y := id) measurable_id hν₂ hMeanν hVarν hν₃ s
  let T := A.real (Ioi (s-m))-V*D (s-m)/2
  let F (y : ℝ) := A.real (Ioi (s-y))
  have hU : |(∫ f, F (Y f) ∂μ)-T| ≤ K*(((K₄+1)/2)*V*Real.sqrt V) :=
    hUpper.trans (mul_le_mul_of_nonneg_left hYB hK)
  have hL : |(∫ y, F y ∂ν)-T| ≤ K*(2*V*Real.sqrt V) :=
    hLower.trans (mul_le_mul_of_nonneg_left hνB hK)
  obtain ⟨hQ,hP⟩ := measureReal_switchBridgeEnergy_momentMatched_pair_eq_shifted_integrals N x
  rw [hQ,hP]
  calc
    _ ≤ |(∫ f, F (Y f) ∂μ)-T|+|T-(∫ y, F y ∂ν)| := abs_sub_le _ _ _
    _ ≤ K*(((K₄+1)/2)*V*Real.sqrt V)+K*(2*V*Real.sqrt V) := add_le_add hU (by rwa [abs_sub_comm])
    _ = _ := by ring

theorem exists_abs_measureReal_switchBridgeEnergy_momentMatched_tail_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 6 ≤ N → ∀ x : ℝ,
      |(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
        (poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N : Measure ℝ).real (Ioi x)| ≤
        C / ((N:ℝ)^3*Real.sqrt ((N:ℝ)^3)) := by
  obtain ⟨K,hK,hBound⟩ := exists_abs_measureReal_switchBridgeEnergy_momentMatched_tail_bound
  let c := 2*(poissonSwitchVarianceRate/Real.pi^2)^2/3
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨K*c*Real.sqrt c, by positivity, fun N hN x ↦ ?_⟩
  let V := poissonSwitchBridgeEnergyOmittedVariance N
  have hn : 0 < N := by omega
  have hV₀ : 0 ≤ V := poissonSwitchBridgeEnergyOmittedVariance_nonneg N
  have hVar := (memLp_two_and_variance_poissonSwitchBridgeEnergy_remainder_le hn).2
  have hEq := (memLp_two_and_variance_poissonSwitchBridgeEnergy_remainder N).2
  rw [hEq] at hVar
  have hV : V ≤ c/(N:ℝ)^3 := hVar.trans_eq (by unfold c; rw [div_mul_eq_div_div])
  calc
    _ ≤ K*V*Real.sqrt V := hBound N hN x
    _ ≤ K*(c/(N:ℝ)^3)*Real.sqrt (c/(N:ℝ)^3) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hV hK) (Real.sqrt_le_sqrt hV) (Real.sqrt_nonneg _)
        (mul_nonneg hK (hV₀.trans hV))
    _ = _ := by
      rw [Real.sqrt_div hc]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

end NHBandPoisson.PlanarPoissonSample
