module

public import NHBandPoisson.GaussianPairDensityTranslationBounds
public import NHBandPoisson.PoissonSwitchBridgeEnergyPartialSumConcentration
public import NHBandPoisson.GaussianPairSquaredNormDensity
public import NHBandPoisson.IndependentDensityShift

/-! The first four sine modes furnish a globally Lipschitz density.
Independent remaining modes preserve the bound. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Interval

namespace NHBandPoisson.PlanarPoissonSample

theorem poissonSwitchBrownianBridgePathLaw_map_sineCoordinateSquarePair {i j : ℕ}
    (hij : i ≠ j) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let v (k : ℕ) := (poissonSwitchBridgeSineVariance k).toNNReal
    μ.map (fun f ↦ (unitIntervalSineCoordinate i f)^2 + (unitIntervalSineCoordinate j f)^2) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (gaussianPairSquaredNormDensity (v i) (v j) t)) := by
  intro μ v
  let L (k : ℕ) (f : C(unitInterval, ℝ)) := unitIntervalSineCoordinate k f
  let P (f : C(unitInterval, ℝ)) := (L i f,L j f)
  let F (p : ℝ × ℝ) := p.1^2+p.2^2
  have hL (k : ℕ) : Measurable (L k) := (unitIntervalSineCoordinate k).continuous.measurable
  have hP : Measurable P := (hL i).prodMk (hL j)
  have hF : Measurable F := by fun_prop
  have hG (k : ℕ) : μ.map (L k) = gaussianReal 0 (v k) :=
    poissonSwitchBrownianBridgePathLaw_map_sineCoordinate k
  have hInd : IndepFun (L i) (L j) μ :=
    iIndepFun_poissonSwitchBrownianBridge_sineCoordinates.indepFun hij
  have hMap : μ.map P = (gaussianReal 0 (v i)).prod (gaussianReal 0 (v j)) := by
    rw [hInd.map_prod_eq_prod_map_map (hL i).aemeasurable (hL j).aemeasurable,hG,hG]
  have hV (k : ℕ) : v k ≠ 0 := (Real.toNNReal_pos.mpr (poissonSwitchBridgeSineVariance_pos k)).ne'
  change μ.map (F ∘ P) = _
  rw [← Measure.map_map hF hP, hMap, gaussianReal_prod_map_squaredNorm_eq_withDensity (hV i) (hV j)]

private theorem coe_toNNReal_poissonSwitchBridgeSineVariance (k : ℕ) :
    ((poissonSwitchBridgeSineVariance k).toNNReal : ℝ) =
      (poissonSwitchVarianceRate/Real.pi^2) / ((k:ℝ)+1)^2 := by
  rw [Real.coe_toNNReal _ (poissonSwitchBridgeSineVariance_pos k).le,
    poissonSwitchBridgeSineVariance, unitIntervalSineFrequency]
  rw [mul_pow, div_mul_eq_div_div]; ring

private theorem gaussianPairSquaredNormDensityBound_sineVariance (i j : ℕ) :
    gaussianPairSquaredNormDensityBound (poissonSwitchBridgeSineVariance i).toNNReal
      (poissonSwitchBridgeSineVariance j).toNNReal =
      (((i:ℝ)+1)*((j:ℝ)+1))/(2*(poissonSwitchVarianceRate/Real.pi^2)) := by
  let a := poissonSwitchVarianceRate / Real.pi^2
  have ha : 0 < a := div_pos poissonSwitchVarianceRate_pos (sq_pos_of_pos Real.pi_pos)
  have hb (k : ℕ) : gaussianRealDensityUpperBound (poissonSwitchBridgeSineVariance k).toNNReal =
      ((k:ℝ)+1) / Real.sqrt (2*Real.pi*a) := by
    unfold gaussianRealDensityUpperBound
    rw [coe_toNNReal_poissonSwitchBridgeSineVariance]
    change (Real.sqrt (2*Real.pi*(a/((k:ℝ)+1)^2)))⁻¹ = _
    rw [show 2*Real.pi*(a/((k:ℝ)+1)^2) = (2*Real.pi*a)/((k:ℝ)+1)^2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity), inv_div]
  unfold gaussianPairSquaredNormDensityBound
  rw [hb, hb, div_mul_div_comm, ← pow_two, Real.sq_sqrt (by positivity)]
  change _ = _ / (2*a)
  field_simp [Real.pi_ne_zero,ha.ne']

set_option maxHeartbeats 2000000 in
theorem exists_density_poissonSwitchBridgeEnergyPartialSum_with_translationBound {N : ℕ} (hN : 4 ≤ N) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let A := μ.map (poissonSwitchBridgeEnergyPartialSum N)
    let a := poissonSwitchVarianceRate/Real.pi^2
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t, g t ∈ Icc 0 (1/a)) ∧
      (∀ s t, |g s-g t| ≤ (17/(2*a^2))*|s-t|) ∧
      IntegrableTranslationBound g (2*(1/a)) ∧
      ∀ s t, A.real (Ioi s) - A.real (Ioi t) = ∫ u in s..t, g u := by
  intro μ A a
  let X := poissonSwitchBridgeEnergyPartialSum 2
  let Y (f : C(unitInterval, ℝ)) := poissonSwitchBridgeEnergyPartialSum 4 f - X f
  let Z (f : C(unitInterval, ℝ)) := poissonSwitchBridgeEnergyPartialSum N f -
    poissonSwitchBridgeEnergyPartialSum 4 f
  let v (k : ℕ) := (poissonSwitchBridgeSineVariance k).toNNReal
  let g := gaussianPairSquaredNormDensity (v 0) (v 1)
  let B := gaussianPairSquaredNormDensityBound (v 2) (v 3)
  let D := gaussianPairRadialRateBound (v 0) (v 1)
  let k (t : ℝ) := ∫ f, g (t-Y f) ∂μ
  let G (t : ℝ) := ∫ f, k (t-Z f) ∂μ
  have ha : 0 < a := div_pos poissonSwitchVarianceRate_pos (sq_pos_of_pos Real.pi_pos)
  have hX : Measurable X := (continuous_poissonSwitchBridgeEnergyPartialSum 2).measurable
  have h4 : Measurable (poissonSwitchBridgeEnergyPartialSum 4) :=
    (continuous_poissonSwitchBridgeEnergyPartialSum 4).measurable
  have hY : Measurable Y := h4.sub hX
  have hZ : Measurable Z := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable.sub h4
  have hIndXY : IndepFun X Y μ := indepFun_poissonSwitchBridgeEnergyPartialSum_block 2 2
  have hInd4Z : IndepFun (poissonSwitchBridgeEnergyPartialSum 4) Z μ := by
    have h := indepFun_poissonSwitchBridgeEnergyPartialSum_block 4 (N-4)
    rwa [Nat.add_sub_of_le hN] at h
  have hEx : X = fun f ↦ (unitIntervalSineCoordinate 0 f)^2 + (unitIntervalSineCoordinate 1 f)^2 := by
    funext f
    simp [X, poissonSwitchBridgeEnergyPartialSum, Finset.sum_range_succ]
  have hEy : Y = fun f ↦ (unitIntervalSineCoordinate 2 f)^2 + (unitIntervalSineCoordinate 3 f)^2 := by
    funext f
    change poissonSwitchBridgeEnergyPartialSum (2+2) f - poissonSwitchBridgeEnergyPartialSum 2 f = _
    simp only [poissonSwitchBridgeEnergyPartialSum, Finset.sum_range_add, add_sub_cancel_left]
    simp [Finset.sum_range_succ]
  have hMapX : μ.map X = volume.withDensity (fun t ↦ ENNReal.ofReal (g t)) := by
    rw [hEx]
    exact poissonSwitchBrownianBridgePathLaw_map_sineCoordinateSquarePair (by decide : (0:ℕ) ≠ 1)
  have hMapY : μ.map Y = volume.withDensity
      (fun t ↦ ENNReal.ofReal (gaussianPairSquaredNormDensity (v 2) (v 3) t)) := by
    rw [hEy]
    exact poissonSwitchBrownianBridgePathLaw_map_sineCoordinateSquarePair (by decide : (2:ℕ) ≠ 3)
  have hConc (x ε : ℝ) (hε : 0 ≤ ε) : μ.map Y (Ioc x (x+ε)) ≤ ENNReal.ofReal (B*ε) := by
    rw [hMapY, withDensity_apply _ measurableSet_Ioc]
    calc
      _ ≤ ∫⁻ _ in Ioc x (x+ε), ENNReal.ofReal B := lintegral_mono fun t ↦
        ENNReal.ofReal_le_ofReal (gaussianPairSquaredNormDensity_mem_Icc (v 2) (v 3) t).2
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, add_sub_cancel_left,
          ← ENNReal.ofReal_mul (by unfold B gaussianPairSquaredNormDensityBound gaussianRealDensityUpperBound; positivity)]
  have hg : Measurable g := measurable_gaussianPairSquaredNormDensity (v 0) (v 1)
  have hC₁ : gaussianPairSquaredNormDensityBound (v 0) (v 1) = 1/a := by
    rw [gaussianPairSquaredNormDensityBound_sineVariance]
    norm_num only [Nat.cast_zero, Nat.cast_one]
    change 2/(2*a) = 1/a
    field_simp [ha.ne'] <;> ring
  have hg₀ (t : ℝ) : 0 ≤ g t := (gaussianPairSquaredNormDensity_mem_Icc (v 0) (v 1) t).1
  have hgC (t : ℝ) : g t ≤ 1/a := (gaussianPairSquaredNormDensity_mem_Icc (v 0) (v 1) t).2.trans_eq hC₁
  have hgZero (t : ℝ) (ht : t < 0) : g t = 0 :=
    indicator_of_notMem (show t ∉ Ici (0:ℝ) from not_le.mpr ht) _
  have hD₀ : 0 ≤ D := by unfold D gaussianPairRadialRateBound; positivity
  have hB₀ : 0 ≤ B := by unfold B gaussianPairSquaredNormDensityBound gaussianRealDensityUpperBound; positivity
  have hD : D = 5/(2*a) := by
    unfold D gaussianPairRadialRateBound
    dsimp only [v]
    rw [coe_toNNReal_poissonSwitchBridgeSineVariance, coe_toNNReal_poissonSwitchBridgeSineVariance]
    norm_num only [Nat.cast_zero, Nat.cast_one]
    change (2*(a/1))⁻¹ + (2*(a/4))⁻¹ = 5/(2*a)
    field_simp [ha.ne'] <;> ring
  have hB : B = 6/a := by
    unfold B
    rw [gaussianPairSquaredNormDensityBound_sineVariance]
    norm_num only [Nat.cast_ofNat]
    change 12/(2*a) = 6/a
    field_simp [ha.ne'] <;> ring
  have hGk := measurable_and_bounds_integral_shift (μ := μ) hY hg hg₀ hgC
  have hGG := measurable_and_bounds_integral_shift (μ := μ) hZ hGk.1 (fun t ↦ (hGk.2 t).1) (fun t ↦ (hGk.2 t).2)
  have hLip (s t : ℝ) : |k s-k t| ≤ (17/(2*a^2))*|s-t| := by
    have hh := abs_integralShiftDensity_sub_le (L := (1/a)*D) hY hg hg₀ hgC hgZero
      (mul_nonneg (one_div_nonneg.mpr ha.le) hD₀) hB₀ (fun s t hs ht ↦ by
        rw [← hC₁]
        exact abs_gaussianPairSquaredNormDensity_sub_le hs ht) hConc s t
    refine hh.trans_eq ?_
    rw [hD, hB]
    field_simp [ha.ne'] <;> ring
  have hT (s t : ℝ) : (μ.map X).real (Ioi s) - (μ.map X).real (Ioi t) = ∫ u in s..t, g u := by
    have hFin : IsProbabilityMeasure (μ.map X) :=
      ⟨by rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
    exact measureReal_Ioi_sub_Ioi_eq_intervalIntegral_of_withDensity hMapX hg hg₀ hgC s t
  have hT4 (s t : ℝ) : (μ.map (poissonSwitchBridgeEnergyPartialSum 4)).real (Ioi s) -
        (μ.map (poissonSwitchBridgeEnergyPartialSum 4)).real (Ioi t) = ∫ u in s..t, k u := by
    have he : (fun f ↦ X f+Y f) = poissonSwitchBridgeEnergyPartialSum 4 := by
      funext f
      dsimp [Y]
      ring
    have hh := measureReal_map_add_Ioi_sub_Ioi_eq_intervalIntegral_of_indepFun hX hY hIndXY hg hg₀ hgC hT s t
    dsimp only at hh
    rwa [he] at hh
  have hv (i : ℕ) : v i ≠ 0 := (Real.toNNReal_pos.mpr (poissonSwitchBridgeSineVariance_pos i)).ne'
  have hgT : IntegrableTranslationBound g (2*(1/a)) := by
    have h := integrableTranslationBound_gaussianPairSquaredNormDensityPower (hv 0) (hv 1) 0
    rw [gaussianPairSquaredNormDensityPower_zero,pow_zero,mul_one,hC₁] at h
    exact h
  refine ⟨G, hGG.1, hGG.2, abs_integral_shift_sub_le_of_lipschitz hZ hGk.1
    (fun t ↦ (hGk.2 t).1) (fun t ↦ (hGk.2 t).2) hLip,
    (hgT.integral_shift μ hY).integral_shift μ hZ,fun s t ↦ ?_⟩
  have he : (fun f ↦ poissonSwitchBridgeEnergyPartialSum 4 f + Z f) =
      poissonSwitchBridgeEnergyPartialSum N := by
    funext f
    dsimp [Z]
    ring
  have hh := measureReal_map_add_Ioi_sub_Ioi_eq_intervalIntegral_of_indepFun h4 hZ hInd4Z hGk.1
    (fun t ↦ (hGk.2 t).1) (fun t ↦ (hGk.2 t).2) hT4 s t
  dsimp only at hh
  rwa [he] at hh

theorem exists_density_poissonSwitchBridgeEnergyPartialSum_lipschitz {N : ℕ} (hN : 4 ≤ N) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let A := μ.map (poissonSwitchBridgeEnergyPartialSum N)
    let a := poissonSwitchVarianceRate/Real.pi^2
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t, g t ∈ Icc 0 (1/a)) ∧
      (∀ s t, |g s-g t| ≤ (17/(2*a^2))*|s-t|) ∧
      ∀ s t, A.real (Ioi s) - A.real (Ioi t) = ∫ u in s..t, g u := by
  intro μ A a
  obtain ⟨g,hg,hB,hL,_,hTail⟩ := exists_density_poissonSwitchBridgeEnergyPartialSum_with_translationBound hN
  exact ⟨g,hg,hB,hL,hTail⟩

end NHBandPoisson.PlanarPoissonSample
