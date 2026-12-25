module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyMomentMatchedTail
public import NHBandPoisson.PoissonSwitchBridgeEnergyLindebergReplacement

/-! Replacing individual omitted modes makes the threshold error
proportional to the sum of cubed sine variances. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Interval Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

private def sineModeThirdMomentBound : ℝ :=
  ((poissonSwitchBridgeEnergyRemainderFourthMomentBound+1)/2+2)*2*Real.sqrt 2

private theorem sineModeThirdMomentBound_nonneg : 0 ≤ sineModeThirdMomentBound := by
  have h : 12 ≤ poissonSwitchBridgeEnergyRemainderFourthMomentBound := le_max_left _ _
  unfold sineModeThirdMomentBound
  positivity [show 0 ≤ poissonSwitchBridgeEnergyRemainderFourthMomentBound by linarith]

set_option maxHeartbeats 2500000 in
private theorem abs_one_mode_tail_shift_sub_gaussian_le
    {A : Measure ℝ} [IsProbabilityMeasure A] {g D : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hD : ∀ t, HasDerivAt g (D t) t)
    (hLip : ∀ s t, |D s-D t| ≤ K*|s-t|)
    (hTail : ∀ a b, A.real (Ioi a)-A.real (Ioi b) = ∫ t in a..b, g t)
    (k : ℕ) (s : ℝ) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let X := poissonSwitchBridgeCenteredSineSquare k
    let v := poissonSwitchBridgeSineVariance k
    let ν := gaussianReal 0 (2*v^2).toNNReal
    |(∫ f, A.real (Ioi (s-X f)) ∂μ) - (∫ y, A.real (Ioi (s-y)) ∂ν)| ≤
      (K*sineModeThirdMomentBound)*v^3 := by
  intro μ X v ν
  let V := 2*v^2
  let M := poissonSwitchBridgeEnergyRemainderFourthMomentBound
  have hv : 0 < v := poissonSwitchBridgeSineVariance_pos k
  have hV : 0 < V := by unfold V; positivity
  have hM : 0 ≤ M := (by norm_num : (0:ℝ)≤12).trans (le_max_left _ _)
  have hX : Measurable X := measurable_poissonSwitchBridgeCenteredSineSquare k
  obtain ⟨hX₄,hM₀,hM₂,hM₄⟩ := memLp_four_and_centered_sine_moments k
  change (∫ f, X f ∂μ) = 0 at hM₀
  change (∫ f, (X f)^2 ∂μ) = V at hM₂
  change (∫ f, (X f)^4 ∂μ) = standardGaussianCenteredSquareFourthMoment*v^4 at hM₄
  have hX₂ : MemLp X 2 μ := hX₄.mono_exponent (by norm_num)
  have hVarX : variance X μ = V := by
    rw [variance_eq_integral hX.aemeasurable, hM₀]
    simpa only [sub_zero] using hM₂
  have hM₄' : (∫ f, (X f)^4 ∂μ) ≤ M*V^2 := by
    rw [hM₄]
    calc
      _ ≤ M*v^4 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold V; nlinarith [sq_nonneg (v^2)]) hM
  obtain ⟨hX₃,hXb⟩ := integrable_abs_cube_and_le_of_second_fourth_moments (X := X) hX hX₂.integrable_sq
    (integrable_pow_of_memLp_four hX₄ (le_refl 4)) hV hM₂ hM₄'
  obtain ⟨hν₃,hνb⟩ := integrable_and_integral_abs_cube_gaussianReal_centered_le (0:ℝ) hV
  have hν₂ : MemLp (id : ℝ → ℝ) 2 ν := memLp_id_gaussianReal 2
  have hν₀ : (∫ y, id y ∂ν) = 0 := integral_id_gaussianReal
  have hVarν : variance (id : ℝ → ℝ) ν = V := by
    change variance id (gaussianReal 0 V.toNNReal) = _
    rw [variance_id_gaussianReal, Real.coe_toNNReal _ hV.le]
  have hA := abs_integral_shifted_tail_sub_quadratic_le hK hD hLip hTail hX hX₂ hM₀ hVarX
    (by simpa only [sub_zero] using hX₃) s
  have hB := abs_integral_shifted_tail_sub_quadratic_le hK hD hLip hTail
    (μ := ν) (Y := id) measurable_id hν₂ hν₀ hVarν hν₃ s
  simp only [id_eq, sub_zero] at hA hB hνb
  let p := A.real (Ioi s)-V*D s/2
  calc
    _ ≤ |(∫ f, A.real (Ioi (s-X f)) ∂μ)-p| + |p-(∫ y, A.real (Ioi (s-y)) ∂ν)| := abs_sub_le _ _ _
    _ ≤ K*(((M+1)/2)*V*Real.sqrt V)+K*(2*V*Real.sqrt V) :=
      add_le_add (hA.trans (mul_le_mul_of_nonneg_left hXb hK))
        (by rw [abs_sub_comm]; exact hB.trans (mul_le_mul_of_nonneg_left hνb hK))
    _ = _ := by
      unfold V sineModeThirdMomentBound
      rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2), Real.sqrt_sq hv.le]
      ring

set_option maxHeartbeats 3000000 in
theorem exists_abs_measureReal_switchBridgeEnergy_momentMatched_tail_fifth_power :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 6 ≤ N → ∀ x : ℝ,
      |(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
        (poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N : Measure ℝ).real (Ioi x)| ≤ C/(N:ℝ)^5 := by
  obtain ⟨K,hK,hDensity⟩ := exists_smooth_density_poissonSwitchBridgeEnergyPartialSum
  let U := K*sineModeThirdMomentBound
  let a := poissonSwitchVarianceRate/Real.pi^2
  have hU : 0 ≤ U := mul_nonneg hK sineModeThirdMomentBound_nonneg
  have ha : 0 < a := div_pos poissonSwitchVarianceRate_pos (sq_pos_of_pos Real.pi_pos)
  refine ⟨U*a^3/5, by positivity, fun N hN x ↦ ?_⟩
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let ν := (poissonSwitchBridgeEnergyGaussianRemainderLaw N : Measure ℝ)
  let G := gaussianReal 0 (poissonSwitchBridgeEnergyOmittedVariance N).toNNReal
  let X := poissonSwitchBridgeEnergyPartialSum N
  let A := μ.map X
  let m := poissonSwitchBridgeEnergyOmittedMean N
  let s := x/(4/Real.pi)⁻¹
  let F (y : ℝ) := A.real (Ioi (s-m-y))
  let r (k : ℕ) := 1/(((N+k:ℕ):ℝ)+1)^6
  let e (k : ℕ) := U*(poissonSwitchBridgeSineVariance (N+k))^3
  have hX : Measurable X := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable
  have hA : IsProbabilityMeasure A :=
    ⟨by unfold A; rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  obtain ⟨g,D,hD,hLip,hTail⟩ := hDensity N hN
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hD t).continuousAt
  have hT : Continuous (fun t ↦ 1-A.real (Ioi t)) := continuous_iff_continuousAt.mpr
    fun t ↦ (hasDerivAt_cdf_of_tail_integral hg hTail t).continuousAt
  have hF : Continuous F := by
    have hArg : Continuous (fun y : ℝ ↦ s-m-y) := continuous_const.sub continuous_id
    have h : Continuous (fun y : ℝ ↦ 1 - (1-A.real (Ioi (s-m-y)))) :=
      continuous_const.sub (hT.comp hArg)
    convert h using 1
    funext y
    change F y = 1-(1-A.real (Ioi (s-m-y)))
    unfold F
    ring
  have hB (y : ℝ) : ‖F y‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (show 0 ≤ F y from ENNReal.toReal_nonneg)]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have he (k : ℕ) : e k = (U*a^3)*r k := by
    unfold e r
    rw [poissonSwitchBridgeSineVariance_eq_div_sq]
    change U*(a/(((N+k:ℕ):ℝ)+1)^2)^3 = _
    simp only [div_pow, ← pow_mul, Nat.reduceMul]
    ring
  have hR : Summable r := summable_reciprocal_power_succ_tail (p := 5) (by decide) N
  have hE : Summable e := (hR.mul_left (U*a^3)).congr fun k ↦ (he k).symm
  have hMode (k : ℕ) (z : ℝ) :
      |(∫ f, F (z+poissonSwitchBridgeCenteredSineSquare (N+k) f) ∂μ) -
        (∫ y, F (z+y) ∂gaussianReal 0 (2*poissonSwitchBridgeSineVariance (N+k)^2).toNNReal)| ≤ e k := by
    have hf (y : ℝ) : F (z+y) = A.real (Ioi ((s-m-z)-y)) := by unfold F; congr 2; ring
    simp_rw [hf]
    exact abs_one_mode_tail_shift_sub_gaussian_le hK hD hLip hTail (N+k) (s-m-z)
  have h := abs_integral_centered_remainder_sub_gaussian_le_of_mode_replacement N hF hB hE
    (fun k ↦ mul_nonneg hU (pow_nonneg (poissonSwitchBridgeSineVariance_pos (N+k)).le _)) hMode
  obtain ⟨hQ,hP⟩ := measureReal_switchBridgeEnergy_momentMatched_pair_eq_shifted_integrals N x
  have hQ' : (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) =
      ∫ f, F (unitIntervalPathEnergy f-X f-m) ∂μ := by
    rw [hQ]
    apply integral_congr_ae
    apply ae_of_all
    intro f
    change A.real (Ioi (s-(unitIntervalPathEnergy f-X f))) =
      A.real (Ioi (s-m-(unitIntervalPathEnergy f-X f-m)))
    congr 2
    ring
  have hP' : (poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N : Measure ℝ).real (Ioi x) =
      ∫ y, F y ∂G := by
    rw [hP]
    let φ (y : ℝ) := m+y
    have hφ : Measurable φ := measurable_id.const_add _
    have hMap : G.map φ = ν := by
      unfold G φ
      rw [gaussianReal_map_const_add, zero_add]
      rfl
    let T (y : ℝ) := A.real (Ioi (s-y))
    have hTmeas : Measurable T := (show Monotone T from fun y z hyz ↦
      measureReal_mono (Ioi_subset_Ioi (sub_le_sub_left hyz s))).measurable
    change (∫ y, T y ∂ν) = _
    rw [← hMap, integral_map hφ.aemeasurable hTmeas.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    change A.real (Ioi (s-(m+y))) = F y
    unfold F
    congr 2
    ring
  rw [hQ',hP']
  refine h.trans ?_
  simp_rw [he, tsum_mul_left]
  have hN₀ : 0 < N := by omega
  have hT := (reciprocal_power_succ_tail_bounds (p := 5) (by decide) hN₀).2
  change (∑' k, r k) ≤ 1/(5*(N:ℝ)^5) at hT
  exact (mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ U*a^3)).trans_eq (by
    simp only [div_eq_mul_inv,mul_inv_rev]; ring)

end NHBandPoisson.PlanarPoissonSample
