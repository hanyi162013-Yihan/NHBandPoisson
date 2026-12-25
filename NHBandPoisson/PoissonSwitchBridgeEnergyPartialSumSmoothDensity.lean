module

public import NHBandPoisson.PoissonSwitchBridgeEnergyPartialSumDensity
public import NHBandPoisson.GaussianPairSquaredNormDensityDerivative
public import NHBandPoisson.IndependentDensityShiftDerivative

/-! Six sine modes give a density whose derivative is globally
Lipschitz. The derivative bound persists when further modes are added. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Interval BigOperators Topology

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 2500000 in
theorem exists_bounded_smooth_density_poissonSwitchBridgeEnergyPartialSum_with_translationBounds :
    ∃ C M L K U : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ 0 ≤ L ∧ 0 ≤ K ∧ 0 ≤ U ∧ ∀ N : ℕ, 6 ≤ N →
      ∃ g D : ℝ → ℝ,
        (∀ t, g t ∈ Icc 0 C) ∧
        (∀ t, |D t| ≤ M) ∧
        (∀ s t, |g s-g t| ≤ L*|s-t|) ∧
        (∀ t, HasDerivAt g (D t) t) ∧
        (∀ s t, |D s-D t| ≤ K*|s-t|) ∧
        IntegrableTranslationBound g U ∧ IntegrableTranslationBound D U ∧
        ∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi s) -
          ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
            (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi t) = ∫ u in s..t, g u := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let a := poissonSwitchVarianceRate/Real.pi^2
  let B := poissonSwitchBridgeEnergyDensityBound
  let L := 17/(2*a^2)
  let v (k : ℕ) := (poissonSwitchBridgeSineVariance k).toNNReal
  let C := gaussianPairSquaredNormDensityBound (v 4) (v 5)
  let Q := gaussianPairRadialRateBound (v 4) (v 5)
  let K := C*L+(C*Q^2+(C*Q)*B)
  let Y := poissonSwitchBridgeEnergyPartialSum 4
  let X (f : C(unitInterval, ℝ)) := poissonSwitchBridgeEnergyPartialSum 6 f-Y f
  let g := gaussianPairSquaredNormDensity (v 4) (v 5)
  let d := gaussianPairSquaredNormDensityDerivMagnitude (v 4) (v 5)
  let h (t : ℝ) := gaussianPairRadialDensity (v 4) (v 5) (max t 0)-gaussianPairRadialDensity (v 4) (v 5) 0
  let G (t : ℝ) := ∫ f, g (t-Y f) ∂μ
  have ha : 0 < a := div_pos poissonSwitchVarianceRate_pos (sq_pos_of_pos Real.pi_pos)
  have hB : 0 ≤ B := poissonSwitchBridgeEnergyDensityBound_pos.le
  have hC : 0 ≤ C := by unfold C gaussianPairSquaredNormDensityBound gaussianRealDensityUpperBound; positivity
  have hQ : 0 ≤ Q := by unfold Q gaussianPairRadialRateBound; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hY : Measurable Y := (continuous_poissonSwitchBridgeEnergyPartialSum 4).measurable
  have h6 : Measurable (poissonSwitchBridgeEnergyPartialSum 6) :=
    (continuous_poissonSwitchBridgeEnergyPartialSum 6).measurable
  have hX : Measurable X := h6.sub hY
  have hg : Measurable g := measurable_gaussianPairSquaredNormDensity _ _
  have hd : Measurable d := measurable_gaussianPairSquaredNormDensityDerivMagnitude _ _
  have hgB (s : ℝ) : g s ∈ Icc 0 C := gaussianPairSquaredNormDensity_mem_Icc _ _ _
  have hdB (s : ℝ) : d s ∈ Icc 0 (C*Q) := gaussianPairSquaredNormDensityDerivMagnitude_mem_Icc _ _ _
  have hg₀ (s : ℝ) (hs : s < 0) : g s = 0 :=
    indicator_of_notMem (show s ∉ Ici (0:ℝ) from not_le.mpr hs) _
  have hMap : μ.map X = volume.withDensity (fun t ↦ ENNReal.ofReal (g t)) := by
    have he : X = fun f ↦ (unitIntervalSineCoordinate 4 f)^2+(unitIntervalSineCoordinate 5 f)^2 := by
      funext f
      change poissonSwitchBridgeEnergyPartialSum (4+2) f-poissonSwitchBridgeEnergyPartialSum 4 f = _
      simp only [poissonSwitchBridgeEnergyPartialSum, Finset.sum_range_add, add_sub_cancel_left]
      simp [Finset.sum_range_succ]
    rw [he]
    exact poissonSwitchBrownianBridgePathLaw_map_sineCoordinateSquarePair (by decide : (4:ℕ) ≠ 5)
  have hInd : IndepFun X Y μ := (indepFun_poissonSwitchBridgeEnergyPartialSum_block 4 2).symm
  have hProbX : IsProbabilityMeasure (μ.map X) :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hTX : ∀ s t, (μ.map X).real (Ioi s)-(μ.map X).real (Ioi t) = ∫ u in s..t, g u :=
    measureReal_Ioi_sub_Ioi_eq_intervalIntegral_of_withDensity hMap hg (fun t ↦ (hgB t).1) (fun t ↦ (hgB t).2)
  have hGY := measurable_and_bounds_integral_shift (μ := μ) hY hg (fun t ↦ (hgB t).1) (fun t ↦ (hgB t).2)
  have hDY := measurable_and_bounds_integral_shift (μ := μ) hY hd (fun t ↦ (hdB t).1) (fun t ↦ (hdB t).2)
  have hConc (s ε : ℝ) (hε : 0 ≤ ε) : μ.map Y (Ioc s (s+ε)) ≤ ENNReal.ofReal (B*ε) :=
    measure_poissonSwitchBridgeEnergyPartialSum_Ioc_le (by decide : 2 ≤ 4) s hε
  have hG : ∀ s t, |G s-G t| ≤ (C*Q+C*B)*|s-t| :=
    abs_integralShiftDensity_sub_le (L := C*Q) hY hg (fun t ↦ (hgB t).1) (fun t ↦ (hgB t).2)
      hg₀ (mul_nonneg hC hQ) hB (fun _ _ hs ht ↦ abs_gaussianPairSquaredNormDensity_sub_le hs ht) hConc
  have hLipG : LipschitzWith (C*Q+C*B).toNNReal G := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
    exact hG s t
  obtain ⟨ρ,hρ,hρB,hρL,hρU,hρT⟩ := exists_density_poissonSwitchBridgeEnergyPartialSum_with_translationBound (N := 4) (by decide)
  have hρC : Continuous ρ := by
    have h : LipschitzWith L.toNNReal ρ := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      rw [Real.coe_toNNReal _ hL, Real.dist_eq, Real.dist_eq]
      exact hρL s t
    exact h.continuous
  let D (t : ℝ) := C*ρ t - ∫ f, d (t-Y f) ∂μ
  let M := C*(1/a)+C*Q
  have hDM : Measurable D := (hρ.const_mul C).sub hDY.1
  have hDB (t : ℝ) : |D t| ≤ M := by
    have he := abs_sub_le (C*ρ t) 0 (∫ f, d (t-Y f) ∂μ)
    simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg hC (hρB t).1),
      abs_of_nonneg (hDY.2 t).1] at he
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_left (hρB t).2 hC) (hDY.2 t).2)
  have hDL (s t : ℝ) : |D s-D t| ≤ K*|s-t| := by
    let J (t : ℝ) := ∫ f, d (t-Y f) ∂μ
    have hh := abs_integralShiftDensity_sub_le (L := C*Q^2) hY hd (fun t ↦ (hdB t).1)
      (fun t ↦ (hdB t).2) (fun _ ht ↦ gaussianPairSquaredNormDensityDerivMagnitude_eq_zero_of_neg ht)
      (by positivity) hB (fun _ _ hs ht ↦ abs_gaussianPairSquaredNormDensityDerivMagnitude_sub_le hs ht) hConc s t
    have he : D s-D t = C*(ρ s-ρ t) - (J s-J t) := by unfold D J; ring
    rw [he]
    have hA := abs_sub_le (C*(ρ s-ρ t)) 0 (J s-J t)
    simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hC] at hA
    refine hA.trans ((add_le_add (mul_le_mul_of_nonneg_left (hρL s t) hC) hh).trans_eq ?_)
    change C*(L*|s-t|)+(C*Q^2+C*Q*B)*|s-t| = K*|s-t|
    unfold K
    ring
  have hh : LipschitzWith (C*Q).toNNReal h := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.coe_toNNReal _ (mul_nonneg hC hQ), Real.dist_eq, Real.dist_eq]
    exact abs_gaussianPairRadialDensity_posPart_sub_le _ _ s t
  have hhBound (t : ℝ) : |h t| ≤ C := by
    have he : gaussianPairRadialDensity (v 4) (v 5) (max t 0) = g (max t 0) :=
      (indicator_of_mem (show max t 0 ∈ Ici (0:ℝ) from le_max_right t 0) _).symm
    unfold h
    rw [he, gaussianPairRadialDensity_zero, abs_of_nonpos (sub_nonpos.mpr (hgB _).2), neg_sub]
    exact sub_le_self _ (hgB _).1
  have hD (t : ℝ) : HasDerivAt G (D t) t :=
    hasDerivAt_integral_shift_with_jump hY (gaussianPairSquaredNormDensity_eq_indicator_add_continuous _ _)
      hh hhBound hd (fun _ hne ↦ hasDerivAt_gaussianPairRadialDensity_posPart hne)
      (measure_map_singleton_eq_zero_of_interval_concentration hY hB hConc) hρC hρT t
  have hT6 (s t : ℝ) :
      (μ.map (poissonSwitchBridgeEnergyPartialSum 6)).real (Ioi s) -
        (μ.map (poissonSwitchBridgeEnergyPartialSum 6)).real (Ioi t) = ∫ u in s..t, G u := by
    have he : (fun f ↦ X f+Y f) = poissonSwitchBridgeEnergyPartialSum 6 := by funext f; unfold X; ring
    have hh := measureReal_map_add_Ioi_sub_Ioi_eq_intervalIntegral_of_indepFun hX hY hInd hg
      (fun t ↦ (hgB t).1) (fun t ↦ (hgB t).2) hTX s t
    dsimp only at hh
    rwa [he] at hh
  let U := 2*C+(C*(2*(1/a))+2*(C*Q))
  have hU : 0 ≤ U := by unfold U; positivity
  have hv (i : ℕ) : v i ≠ 0 := (Real.toNNReal_pos.mpr (poissonSwitchBridgeSineVariance_pos i)).ne'
  have hgU : IntegrableTranslationBound g (2*C) := by
    have h := integrableTranslationBound_gaussianPairSquaredNormDensityPower (hv 4) (hv 5) 0
    rw [gaussianPairSquaredNormDensityPower_zero,pow_zero,mul_one] at h
    exact h
  have hdU : IntegrableTranslationBound d (2*(C*Q)) := by
    have h := integrableTranslationBound_gaussianPairSquaredNormDensityPower (hv 4) (hv 5) 1
    rw [gaussianPairSquaredNormDensityPower_one,pow_one] at h
    exact h
  have hGU : IntegrableTranslationBound G U :=
    (hgU.integral_shift μ hY).mono (by unfold U; exact le_add_of_nonneg_right (by positivity))
  have hDU : IntegrableTranslationBound D U := by
    have h := (hρU.const_mul C).sub (hdU.integral_shift μ hY)
    rw [abs_of_nonneg hC] at h
    exact h.mono (by unfold U; exact le_add_of_nonneg_left (by positivity))
  refine ⟨C,M,C*Q+C*B,K,U,hC,by unfold M; positivity,by positivity,hK,hU,fun N hN ↦ ?_⟩
  let Z (f : C(unitInterval, ℝ)) := poissonSwitchBridgeEnergyPartialSum N f-poissonSwitchBridgeEnergyPartialSum 6 f
  have hZ : Measurable Z := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable.sub h6
  have hIndZ : IndepFun (poissonSwitchBridgeEnergyPartialSum 6) Z μ := by
    have hh := indepFun_poissonSwitchBridgeEnergyPartialSum_block 6 (N-6)
    rwa [Nat.add_sub_of_le hN] at hh
  have hGB (t : ℝ) : |G t| ≤ C := by
    rw [abs_of_nonneg (hGY.2 t).1]
    exact (hGY.2 t).2
  have hGI := measurable_and_bounds_integral_shift (μ := μ) hZ hGY.1
    (fun t ↦ (hGY.2 t).1) (fun t ↦ (hGY.2 t).2)
  refine ⟨(fun t ↦ ∫ f, G (t-Z f) ∂μ), (fun t ↦ ∫ f, D (t-Z f) ∂μ), hGI.2, ?_,
    abs_integral_shift_sub_le_of_abs_bound hZ hGY.1 hGB hG, ?_,
    abs_integral_shift_sub_le_of_abs_bound hZ hDM hDB hDL,hGU.integral_shift μ hZ,hDU.integral_shift μ hZ,?_⟩
  · intro t
    apply abs_integral_le_integral_abs.trans
    calc
      _ ≤ ∫ _f : C(unitInterval, ℝ), M ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
          (ae_of_all _ fun f ↦ hDB (t-Z f))
      _ = M := by simp
  · intro t
    have hI : Integrable (fun f ↦ G (t-Z f)) μ :=
      Integrable.of_bound (hGY.1.comp (measurable_const.sub hZ)).aestronglyMeasurable C
        (ae_of_all _ fun f ↦ by rw [Real.norm_of_nonneg (hGY.2 _).1]; exact (hGY.2 _).2)
    exact hasDerivAt_integral_shift_of_lipschitz hZ hGY.1 hDM hLipG t hI (ae_of_all _ fun f ↦ hD (t-Z f))
  · intro s t
    have he : (fun f ↦ poissonSwitchBridgeEnergyPartialSum 6 f+Z f) = poissonSwitchBridgeEnergyPartialSum N := by
      funext f
      unfold Z
      ring
    have hh := measureReal_map_add_Ioi_sub_Ioi_eq_intervalIntegral_of_indepFun h6 hZ hIndZ hGY.1
      (fun t ↦ (hGY.2 t).1) (fun t ↦ (hGY.2 t).2) hT6 s t
    dsimp only at hh
    rwa [he] at hh

theorem exists_bounded_smooth_density_poissonSwitchBridgeEnergyPartialSum :
    ∃ C M L K : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ 0 ≤ L ∧ 0 ≤ K ∧ ∀ N : ℕ, 6 ≤ N →
      ∃ g D : ℝ → ℝ,
        (∀ t, g t ∈ Icc 0 C) ∧
        (∀ t, |D t| ≤ M) ∧
        (∀ s t, |g s-g t| ≤ L*|s-t|) ∧
        (∀ t, HasDerivAt g (D t) t) ∧
        (∀ s t, |D s-D t| ≤ K*|s-t|) ∧
        ∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi s) -
          ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
            (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi t) = ∫ u in s..t, g u := by
  obtain ⟨C,M,L,K,U,hC,hM,hL,hK,_,h⟩ :=
    exists_bounded_smooth_density_poissonSwitchBridgeEnergyPartialSum_with_translationBounds
  refine ⟨C,M,L,K,hC,hM,hL,hK,fun N hN ↦ ?_⟩
  obtain ⟨g,D,hB,hDB,hGL,hD,hDL,_,_,hTail⟩ := h N hN
  exact ⟨g,D,hB,hDB,hGL,hD,hDL,hTail⟩

theorem exists_smooth_density_poissonSwitchBridgeEnergyPartialSum :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 6 ≤ N →
      ∃ g D : ℝ → ℝ,
        (∀ t, HasDerivAt g (D t) t) ∧
        (∀ s t, |D s-D t| ≤ K*|s-t|) ∧
        ∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi s) -
          ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
            (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi t) = ∫ u in s..t, g u := by
  obtain ⟨_,_,_,K,_,_,_,hK,h⟩ := exists_bounded_smooth_density_poissonSwitchBridgeEnergyPartialSum
  refine ⟨K,hK,fun N hN ↦ ?_⟩
  obtain ⟨g,D,_,_,_,hD,hL,hT⟩ := h N hN
  exact ⟨g,D,hD,hL,hT⟩

end NHBandPoisson.PlanarPoissonSample
