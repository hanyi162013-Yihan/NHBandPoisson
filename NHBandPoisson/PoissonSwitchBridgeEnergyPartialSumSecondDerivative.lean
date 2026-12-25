module

public import NHBandPoisson.PoissonSwitchBridgeEnergyPartialSumSmoothDensity
public import NHBandPoisson.GaussianPairWeightedDensityShift

/-! Convolving six modes with two more smooths both jumps in the two-mode
density and its first derivative. The resulting second derivative is Lipschitz. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Interval BigOperators Topology

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 2500000 in
theorem exists_bounded_twice_smooth_density_poissonSwitchBridgeEnergyPartialSum_with_translationBounds :
    ∃ C M P L Q K T : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ 0 ≤ P ∧ 0 ≤ L ∧ 0 ≤ Q ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ N : ℕ, 8 ≤ N →
      ∃ g D H : ℝ → ℝ,
        (∀ t, g t ∈ Icc 0 C) ∧
        (∀ t, |D t| ≤ M) ∧
        (∀ t, |H t| ≤ P) ∧
        (∀ s t, |g s-g t| ≤ L*|s-t|) ∧
        (∀ s t, |D s-D t| ≤ Q*|s-t|) ∧
        (∀ t, HasDerivAt g (D t) t) ∧
        (∀ t, HasDerivAt D (H t) t) ∧
        (∀ s t, |H s-H t| ≤ K*|s-t|) ∧
        IntegrableTranslationBound g T ∧ IntegrableTranslationBound D T ∧ IntegrableTranslationBound H T ∧
        ∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi s) -
          ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
            (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi t) = ∫ u in s..t, g u := by
  let Ω := C(unitInterval, ℝ)
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure Ω)
  let B := poissonSwitchBridgeEnergyDensityBound
  let v (k : ℕ) := (poissonSwitchBridgeSineVariance k).toNNReal
  let C := gaussianPairSquaredNormDensityBound (v 6) (v 7)
  let Q := gaussianPairRadialRateBound (v 6) (v 7)
  let U (j : ℕ) := C*Q^j
  let R := gaussianPairRadialDensityPower (v 6) (v 7)
  let g := gaussianPairSquaredNormDensityPower (v 6) (v 7)
  let Y := poissonSwitchBridgeEnergyPartialSum 6
  let X (f : Ω) := poissonSwitchBridgeEnergyPartialSum 8 f-Y f
  let J (j : ℕ) (t : ℝ) := ∫ f, g j (t-Y f) ∂μ
  have hB : 0 ≤ B := poissonSwitchBridgeEnergyDensityBound_pos.le
  have hC : 0 ≤ C := by unfold C gaussianPairSquaredNormDensityBound gaussianRealDensityUpperBound; positivity
  have hQ : 0 ≤ Q := by unfold Q gaussianPairRadialRateBound; positivity
  have hU (j : ℕ) : 0 ≤ U j := by unfold U; positivity
  have hY : Measurable Y := (continuous_poissonSwitchBridgeEnergyPartialSum 6).measurable
  have h8 : Measurable (poissonSwitchBridgeEnergyPartialSum 8) :=
    (continuous_poissonSwitchBridgeEnergyPartialSum 8).measurable
  have hX : Measurable X := h8.sub hY
  have hg (j : ℕ) : Measurable (g j) := measurable_gaussianPairSquaredNormDensityPower _ _ _
  have hgB (j : ℕ) (t : ℝ) : g j t ∈ Icc 0 (U j) := gaussianPairSquaredNormDensityPower_mem_Icc _ _ _ _
  have hJ (j : ℕ) : Measurable (J j) ∧ ∀ t, J j t ∈ Icc 0 (U j) :=
    measurable_and_bounds_integral_shift hY (hg j) (fun t ↦ (hgB j t).1) (fun t ↦ (hgB j t).2)
  have hConc (s ε : ℝ) (hε : 0 ≤ ε) : μ.map Y (Ioc s (s+ε)) ≤ ENNReal.ofReal (B*ε) :=
    measure_poissonSwitchBridgeEnergyPartialSum_Ioc_le (by decide : 2 ≤ 6) s hε
  obtain ⟨A,M,L,K,L₁,hA,hM,hL,hK,hL₁,hρ⟩ :=
    exists_bounded_smooth_density_poissonSwitchBridgeEnergyPartialSum_with_translationBounds
  obtain ⟨ρ,P,hρB,hPB,hρL,hP,hPL,hρU,hPU,hρT⟩ := hρ 6 le_rfl
  have hρC : Continuous ρ := continuous_iff_continuousAt.mpr fun t ↦ (hP t).continuousAt
  have hPC : Continuous P := by
    have h : LipschitzWith K.toNNReal P := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      rw [Real.coe_toNNReal _ hK,Real.dist_eq,Real.dist_eq]
      exact hPL s t
    exact h.continuous
  have hS (j : ℕ) : R j 0 ∈ Icc 0 (U j) ∧
      (∀ t, J j t ∈ Icc 0 (U j)) ∧
      (∀ s t, |J j s-J j t| ≤ (U (j+1)+U j*B)*|s-t|) ∧
      ∀ t, HasDerivAt (J j) (R j 0*ρ t-J (j+1) t) t :=
    gaussianPairWeightedDensityShift_properties hY hρC hρT hB hConc (v 6) (v 7) j
  have hR (j : ℕ) : R j 0 ∈ Icc 0 (U j) := (hS j).1
  have hJL (j : ℕ) (s t : ℝ) : |J j s-J j t| ≤ (U (j+1)+U j*B)*|s-t| := (hS j).2.2.1 s t
  have hJD (j : ℕ) (t : ℝ) : HasDerivAt (J j) (R j 0*ρ t-J (j+1) t) t := (hS j).2.2.2 t
  let D (t : ℝ) := R 0 0*ρ t-J 1 t
  let H (t : ℝ) := R 0 0*P t-R 1 0*ρ t+J 2 t
  let KD := R 0 0*L+(U 2+U 1*B)
  let KH := R 0 0*K+R 1 0*L+(U 3+U 2*B)
  let MD := R 0 0*A+U 1
  let MH := R 0 0*M+R 1 0*A+U 2
  have hKD : 0 ≤ KD := by unfold KD; positivity [(hR 0).1,hU 1,hU 2]
  have hKH : 0 ≤ KH := by unfold KH; positivity [(hR 0).1,(hR 1).1,hU 2,hU 3]
  have hD (t : ℝ) : HasDerivAt (J 0) (D t) t := hJD 0 t
  have hH (t : ℝ) : HasDerivAt D (H t) t := by
    have hd := ((hP t).const_mul (R 0 0)).sub (hJD 1 t)
    convert hd using 1
    dsimp only [H]
    ring
  have hDM : Measurable D := (hρC.measurable.const_mul _).sub (hJ 1).1
  have hHM : Measurable H := ((hPC.measurable.const_mul _).sub (hρC.measurable.const_mul _)).add (hJ 2).1
  have hDB (t : ℝ) : |D t| ≤ MD := by
    unfold D MD
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (hR 0).1,abs_of_nonneg (hρB t).1,abs_of_nonneg ((hJ 1).2 t).1]
    exact add_le_add (mul_le_mul_of_nonneg_left (hρB t).2 (hR 0).1) ((hJ 1).2 t).2
  have hHB (t : ℝ) : |H t| ≤ MH := by
    unfold H MH
    refine ((abs_add_le (R 0 0*P t-R 1 0*ρ t) (J 2 t)).trans
      (add_le_add (abs_sub (R 0 0*P t) (R 1 0*ρ t)) (le_refl |J 2 t|))).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (hR 0).1,abs_of_nonneg (hR 1).1,abs_of_nonneg (hρB t).1,
      abs_of_nonneg ((hJ 2).2 t).1]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hPB t) (hR 0).1)
      (mul_le_mul_of_nonneg_left (hρB t).2 (hR 1).1)) ((hJ 2).2 t).2
  have hDL (s t : ℝ) : |D s-D t| ≤ KD*|s-t| := by
    rw [show D s-D t = R 0 0*(ρ s-ρ t)-(J 1 s-J 1 t) by unfold D; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (hR 0).1]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hρL s t) (hR 0).1) (hJL 1 s t)).trans_eq ?_
    unfold KD
    ring
  have hHL (s t : ℝ) : |H s-H t| ≤ KH*|s-t| := by
    rw [show H s-H t = (R 0 0*(P s-P t)-R 1 0*(ρ s-ρ t))+(J 2 s-J 2 t) by unfold H; ring]
    refine ((abs_add_le (R 0 0*(P s-P t)-R 1 0*(ρ s-ρ t)) (J 2 s-J 2 t)).trans
      (add_le_add (abs_sub (R 0 0*(P s-P t)) (R 1 0*(ρ s-ρ t))) (le_refl |J 2 s-J 2 t|))).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (hR 0).1,abs_of_nonneg (hR 1).1]
    refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hPL s t) (hR 0).1)
      (mul_le_mul_of_nonneg_left (hρL s t) (hR 1).1)) (hJL 2 s t)).trans_eq ?_
    unfold KH
    ring
  have hMap : μ.map X = volume.withDensity (fun t ↦ ENNReal.ofReal (g 0 t)) := by
    have he : X = fun f ↦ (unitIntervalSineCoordinate 6 f)^2+(unitIntervalSineCoordinate 7 f)^2 := by
      funext f
      change poissonSwitchBridgeEnergyPartialSum (6+2) f-poissonSwitchBridgeEnergyPartialSum 6 f = _
      simp only [poissonSwitchBridgeEnergyPartialSum,Finset.sum_range_add,add_sub_cancel_left]
      simp [Finset.sum_range_succ]
    unfold g
    rw [he,gaussianPairSquaredNormDensityPower_zero]
    exact poissonSwitchBrownianBridgePathLaw_map_sineCoordinateSquarePair (by decide : (6:ℕ) ≠ 7)
  have hProbX : IsProbabilityMeasure (μ.map X) :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hTX := measureReal_Ioi_sub_Ioi_eq_intervalIntegral_of_withDensity hMap (hg 0)
    (fun t ↦ (hgB 0 t).1) (fun t ↦ (hgB 0 t).2)
  have hT8 (s t : ℝ) :
      (μ.map (poissonSwitchBridgeEnergyPartialSum 8)).real (Ioi s) -
        (μ.map (poissonSwitchBridgeEnergyPartialSum 8)).real (Ioi t) = ∫ u in s..t, J 0 u := by
    have he : (fun f ↦ X f+Y f) = poissonSwitchBridgeEnergyPartialSum 8 := by funext f; unfold X; ring
    have hInd : IndepFun X Y μ := (indepFun_poissonSwitchBridgeEnergyPartialSum_block 6 2).symm
    have hh := measureReal_map_add_Ioi_sub_Ioi_eq_intervalIntegral_of_indepFun hX hY hInd (hg 0)
      (fun t ↦ (hgB 0 t).1) (fun t ↦ (hgB 0 t).2) hTX s t
    dsimp only at hh
    rwa [he] at hh
  have hMD : 0 ≤ MD := by unfold MD; positivity [(hR 0).1,hU 1]
  have hMH : 0 ≤ MH := by unfold MH; positivity [(hR 0).1,(hR 1).1,hU 2]
  have hLipJ : 0 ≤ U 1+U 0*B := by positivity [hU 1,hU 0]
  let T₀ := 2*U 0
  let T₁ := R 0 0*L₁+2*U 1
  let T₂ := (R 0 0*L₁+R 1 0*L₁)+2*U 2
  let T := T₀+T₁+T₂
  have hv (i : ℕ) : v i ≠ 0 := (Real.toNNReal_pos.mpr (poissonSwitchBridgeSineVariance_pos i)).ne'
  have hJU (j : ℕ) : IntegrableTranslationBound (J j) (2*U j) :=
    (integrableTranslationBound_gaussianPairSquaredNormDensityPower (hv 6) (hv 7) j).integral_shift μ hY
  have hD₁ : IntegrableTranslationBound D T₁ := by
    have h := (hρU.const_mul (R 0 0)).sub (hJU 1)
    rw [abs_of_nonneg (hR 0).1] at h
    exact h
  have hH₂ : IntegrableTranslationBound H T₂ := by
    have h := ((hPU.const_mul (R 0 0)).sub (hρU.const_mul (R 1 0))).add (hJU 2)
    rw [abs_of_nonneg (hR 0).1,abs_of_nonneg (hR 1).1] at h
    exact h
  have hT₀ : 0 ≤ T₀ := by unfold T₀; positivity [hU 0]
  have hT₁ : 0 ≤ T₁ := by unfold T₁; positivity [(hR 0).1,hU 1]
  have hT₂ : 0 ≤ T₂ := by unfold T₂; positivity [(hR 0).1,(hR 1).1,hU 2]
  have hT : 0 ≤ T := by unfold T; positivity
  refine ⟨U 0,MD,MH,U 1+U 0*B,KD,KH,T,hU 0,hMD,hMH,hLipJ,hKD,hKH,hT,fun N hN ↦ ?_⟩
  let Z (f : Ω) := poissonSwitchBridgeEnergyPartialSum N f-poissonSwitchBridgeEnergyPartialSum 8 f
  have hZ : Measurable Z := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable.sub h8
  have hIndZ : IndepFun (poissonSwitchBridgeEnergyPartialSum 8) Z μ := by
    have hh := indepFun_poissonSwitchBridgeEnergyPartialSum_block 8 (N-8)
    rwa [Nat.add_sub_of_le hN] at hh
  have hJB (t : ℝ) : |J 0 t| ≤ U 0 := by
    rw [abs_of_nonneg ((hJ 0).2 t).1]
    exact ((hJ 0).2 t).2
  have hS (F : ℝ → ℝ) {C : ℝ} (hF : ∀ t, |F t| ≤ C) (t : ℝ) :
      |∫ f, F (t-Z f) ∂μ| ≤ C := by
    rw [← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (μ := μ)
      (ae_of_all _ fun f ↦ show ‖F (t-Z f)‖ ≤ C by rw [Real.norm_eq_abs]; exact hF _)
    simpa only [probReal_univ,mul_one] using h
  have hN₀ := (measurable_and_bounds_integral_shift (μ := μ) hZ (hJ 0).1
    (fun t ↦ ((hJ 0).2 t).1) (fun t ↦ ((hJ 0).2 t).2)).2
  refine ⟨(fun t ↦ ∫ f, J 0 (t-Z f) ∂μ),(fun t ↦ ∫ f, D (t-Z f) ∂μ),
    (fun t ↦ ∫ f, H (t-Z f) ∂μ),hN₀,hS D hDB,hS H hHB,
    abs_integral_shift_sub_le_of_abs_bound hZ (hJ 0).1 hJB (hJL 0),
    abs_integral_shift_sub_le_of_abs_bound hZ hDM hDB hDL,?_,?_,
    abs_integral_shift_sub_le_of_abs_bound hZ hHM hHB hHL,
    ((hJU 0).integral_shift μ hZ).mono (by unfold T; linarith),
    (hD₁.integral_shift μ hZ).mono (by unfold T; linarith),
    (hH₂.integral_shift μ hZ).mono (by unfold T; linarith),?_⟩
  · intro t
    have hLip : LipschitzWith (U 1+U 0*B).toNNReal (J 0) := by
      apply LipschitzWith.of_dist_le_mul
      intro s r
      rw [Real.coe_toNNReal _ (by positivity [hU 1,hU 0]),Real.dist_eq,Real.dist_eq]
      exact hJL 0 s r
    have hI : Integrable (fun f ↦ J 0 (t-Z f)) μ :=
      Integrable.of_bound ((hJ 0).1.comp (measurable_const.sub hZ)).aestronglyMeasurable (U 0)
        (ae_of_all _ fun f ↦ by rw [Real.norm_of_nonneg ((hJ 0).2 _).1]; exact ((hJ 0).2 _).2)
    exact hasDerivAt_integral_shift_of_lipschitz hZ (hJ 0).1 hDM hLip t hI (ae_of_all _ fun f ↦ hD (t-Z f))
  · intro t
    have hLip : LipschitzWith KD.toNNReal D := by
      apply LipschitzWith.of_dist_le_mul
      intro s r
      rw [Real.coe_toNNReal _ hKD,Real.dist_eq,Real.dist_eq]
      exact hDL s r
    have hI : Integrable (fun f ↦ D (t-Z f)) μ :=
      Integrable.of_bound (hDM.comp (measurable_const.sub hZ)).aestronglyMeasurable MD
        (ae_of_all _ fun f ↦ by rw [Real.norm_eq_abs]; exact hDB _)
    exact hasDerivAt_integral_shift_of_lipschitz hZ hDM hHM hLip t hI (ae_of_all _ fun f ↦ hH (t-Z f))
  · intro s t
    have he : (fun f ↦ poissonSwitchBridgeEnergyPartialSum 8 f+Z f) = poissonSwitchBridgeEnergyPartialSum N := by
      funext f
      unfold Z
      ring
    have hh := measureReal_map_add_Ioi_sub_Ioi_eq_intervalIntegral_of_indepFun h8 hZ hIndZ (hJ 0).1
      (fun t ↦ ((hJ 0).2 t).1) (fun t ↦ ((hJ 0).2 t).2) hT8 s t
    dsimp only at hh
    rwa [he] at hh

theorem exists_bounded_twice_smooth_density_poissonSwitchBridgeEnergyPartialSum :
    ∃ C M P L Q K : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ 0 ≤ P ∧ 0 ≤ L ∧ 0 ≤ Q ∧ 0 ≤ K ∧ ∀ N : ℕ, 8 ≤ N →
      ∃ g D H : ℝ → ℝ,
        (∀ t, g t ∈ Icc 0 C) ∧
        (∀ t, |D t| ≤ M) ∧
        (∀ t, |H t| ≤ P) ∧
        (∀ s t, |g s-g t| ≤ L*|s-t|) ∧
        (∀ s t, |D s-D t| ≤ Q*|s-t|) ∧
        (∀ t, HasDerivAt g (D t) t) ∧
        (∀ t, HasDerivAt D (H t) t) ∧
        (∀ s t, |H s-H t| ≤ K*|s-t|) ∧
        ∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi s) -
          ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
            (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi t) = ∫ u in s..t, g u := by
  obtain ⟨C,M,P,L,Q,K,T,hC,hM,hP,hL,hQ,hK,_,h⟩ :=
    exists_bounded_twice_smooth_density_poissonSwitchBridgeEnergyPartialSum_with_translationBounds
  refine ⟨C,M,P,L,Q,K,hC,hM,hP,hL,hQ,hK,fun N hN ↦ ?_⟩
  obtain ⟨g,D,H,hB,hDB,hHB,hGL,hDL,hD,hH,hHL,_,_,_,hTail⟩ := h N hN
  exact ⟨g,D,H,hB,hDB,hHB,hGL,hDL,hD,hH,hHL,hTail⟩

theorem exists_twice_smooth_density_poissonSwitchBridgeEnergyPartialSum :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 8 ≤ N →
      ∃ g D H : ℝ → ℝ,
        (∀ t, HasDerivAt g (D t) t) ∧
        (∀ t, HasDerivAt D (H t) t) ∧
        (∀ s t, |H s-H t| ≤ K*|s-t|) ∧
        ∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi s) -
          ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
            (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi t) = ∫ u in s..t, g u := by
  obtain ⟨_,_,_,_,_,K,_,_,_,_,_,hK,h⟩ := exists_bounded_twice_smooth_density_poissonSwitchBridgeEnergyPartialSum
  refine ⟨K,hK,fun N hN ↦ ?_⟩
  obtain ⟨g,D,H,_,_,_,_,_,hD,hH,hHL,hTail⟩ := h N hN
  exact ⟨g,D,H,hD,hH,hHL,hTail⟩

end NHBandPoisson.PlanarPoissonSample
