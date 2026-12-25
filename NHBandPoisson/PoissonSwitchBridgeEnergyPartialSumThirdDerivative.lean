module

public import NHBandPoisson.PoissonSwitchBridgeEnergyPartialSumSecondDerivative
public import NHBandPoisson.GaussianPairWeightedDensityShift
public import NHBandPoisson.PoissonSwitchBridgeEnergyRemainderVariance
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyMeanCorrectedTruncation

/-! Ten retained sine modes give a density with a bounded, globally
Lipschitz third derivative. The bounds persist for additional modes. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Interval BigOperators Topology

namespace NHBandPoisson.PlanarPoissonSample

private theorem lipschitzWith_of_abs_derivative_le {f D : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hD : ∀ t, HasDerivAt f (D t) t) (hB : ∀ t, |D t| ≤ M) :
    LipschitzWith M.toNNReal f := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.coe_toNNReal _ hM,Real.dist_eq,Real.dist_eq]
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := M) (fun x _ ↦ (hD x).hasDerivWithinAt)
    (fun x _ ↦ by rw [Real.norm_eq_abs]; exact hB x) (mem_univ t) (mem_univ s)
  simpa only [Real.norm_eq_abs] using h

private theorem abs_four_term_le (a b c d : ℝ) :
    |a-b+c-d| ≤ |a|+|b|+|c|+|d| := by
  exact (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (abs_sub a b) le_rfl)) le_rfl)

set_option maxHeartbeats 2500000 in
theorem exists_thrice_smooth_density_poissonSwitchBridgeEnergy_and_partialSums_with_translationBounds :
    ∃ M K V : ℝ, 0 ≤ M ∧ 0 ≤ K ∧ 0 ≤ V ∧
      ∃ gLimit DLimit HLimit JLimit : ℝ → ℝ,
        (∀ t, HasDerivAt gLimit (DLimit t) t) ∧
        (∀ t, HasDerivAt DLimit (HLimit t) t) ∧
        (∀ t, HasDerivAt HLimit (JLimit t) t) ∧
        (∀ t, |DLimit t| ≤ M ∧ |HLimit t| ≤ M ∧ |JLimit t| ≤ M) ∧
        (∀ s t, |DLimit s-DLimit t| ≤ K*|s-t| ∧ |HLimit s-HLimit t| ≤ K*|s-t| ∧
          |JLimit s-JLimit t| ≤ K*|s-t|) ∧
        (IntegrableTranslationBound gLimit V ∧ IntegrableTranslationBound DLimit V ∧
          IntegrableTranslationBound HLimit V ∧ IntegrableTranslationBound JLimit V) ∧
        (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          unitIntervalPathEnergy).real (Ioi s) -
          ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
            unitIntervalPathEnergy).real (Ioi t) = ∫ u in s..t, gLimit u) ∧
        ∀ N : ℕ, 10 ≤ N → ∃ g D H J : ℝ → ℝ,
          (∀ t, HasDerivAt g (D t) t) ∧
          (∀ t, HasDerivAt D (H t) t) ∧
          (∀ t, HasDerivAt H (J t) t) ∧
          (∀ t, |D t| ≤ M ∧ |H t| ≤ M ∧ |J t| ≤ M) ∧
          (∀ s t, |D s-D t| ≤ K*|s-t| ∧ |H s-H t| ≤ K*|s-t| ∧ |J s-J t| ≤ K*|s-t|) ∧
          (IntegrableTranslationBound g V ∧ IntegrableTranslationBound D V ∧
            IntegrableTranslationBound H V ∧ IntegrableTranslationBound J V) ∧
          (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
            (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi s) -
            ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
              (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi t) = ∫ u in s..t, g u) ∧
          (∀ t, |D t-DLimit t| ≤ K*poissonSwitchBridgeEnergyOmittedMean N ∧
            |H t-HLimit t| ≤ K*poissonSwitchBridgeEnergyOmittedMean N ∧
            |J t-JLimit t| ≤ K*poissonSwitchBridgeEnergyOmittedMean N) ∧
          (∫ t, |D t-DLimit t|) ≤ V*poissonSwitchBridgeEnergyOmittedMean N ∧
          (∫ t, |H t-HLimit t|) ≤ V*poissonSwitchBridgeEnergyOmittedMean N ∧
          (∫ t, |J t-JLimit t|) ≤ V*poissonSwitchBridgeEnergyOmittedMean N := by
  let Ω := C(unitInterval, ℝ)
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure Ω)
  let B := poissonSwitchBridgeEnergyDensityBound
  let v (k : ℕ) := (poissonSwitchBridgeSineVariance k).toNNReal
  let C := gaussianPairSquaredNormDensityBound (v 8) (v 9)
  let Q := gaussianPairRadialRateBound (v 8) (v 9)
  let U (j : ℕ) := C*Q^j
  let R (j : ℕ) := gaussianPairRadialDensityPower (v 8) (v 9) j 0
  let g := gaussianPairSquaredNormDensityPower (v 8) (v 9)
  let Y := poissonSwitchBridgeEnergyPartialSum 8
  let X (f : Ω) := poissonSwitchBridgeEnergyPartialSum 10 f-Y f
  let S (j : ℕ) (t : ℝ) := ∫ f, g j (t-Y f) ∂μ
  have hB : 0 ≤ B := poissonSwitchBridgeEnergyDensityBound_pos.le
  have hC : 0 ≤ C := by unfold C gaussianPairSquaredNormDensityBound gaussianRealDensityUpperBound; positivity
  have hQ : 0 ≤ Q := by unfold Q gaussianPairRadialRateBound; positivity
  have hU (j : ℕ) : 0 ≤ U j := by unfold U; positivity
  have hY : Measurable Y := (continuous_poissonSwitchBridgeEnergyPartialSum 8).measurable
  have h10 : Measurable (poissonSwitchBridgeEnergyPartialSum 10) :=
    (continuous_poissonSwitchBridgeEnergyPartialSum 10).measurable
  have hX : Measurable X := h10.sub hY
  have hg (j : ℕ) : Measurable (g j) := measurable_gaussianPairSquaredNormDensityPower _ _ _
  have hgB (j : ℕ) (t : ℝ) : g j t ∈ Icc 0 (U j) := gaussianPairSquaredNormDensityPower_mem_Icc _ _ _ _
  have hConc (s ε : ℝ) (hε : 0 ≤ ε) : μ.map Y (Ioc s (s+ε)) ≤ ENNReal.ofReal (B*ε) :=
    measure_poissonSwitchBridgeEnergyPartialSum_Ioc_le (by decide : 2 ≤ 8) s hε
  obtain ⟨c₀,c₁,c₂,k₀,k₁,k₂,L₁,hc₀,hc₁,hc₂,hk₀,hk₁,hk₂,hL₁,hDensity⟩ :=
    exists_bounded_twice_smooth_density_poissonSwitchBridgeEnergyPartialSum_with_translationBounds
  obtain ⟨ρ,P,T,hρB,hPB,hTB,hρL,hPL,hP,hT,hTL,hρU,hPU,hTU,hρT⟩ := hDensity 8 le_rfl
  have hρC : Continuous ρ := continuous_iff_continuousAt.mpr fun t ↦ (hP t).continuousAt
  have hS (j : ℕ) : R j ∈ Icc 0 (U j) ∧
      (∀ t, S j t ∈ Icc 0 (U j)) ∧
      (∀ s t, |S j s-S j t| ≤ (U (j+1)+U j*B)*|s-t|) ∧
      ∀ t, HasDerivAt (S j) (R j*ρ t-S (j+1) t) t :=
    gaussianPairWeightedDensityShift_properties hY hρC hρT hB hConc (v 8) (v 9) j
  have hR (j : ℕ) : 0 ≤ R j := (hS j).1.1
  let D (t : ℝ) := R 0*ρ t-S 1 t
  let H (t : ℝ) := R 0*P t-R 1*ρ t+S 2 t
  let J (t : ℝ) := R 0*T t-R 1*P t+R 2*ρ t-S 3 t
  have hD (t : ℝ) : HasDerivAt (S 0) (D t) t := (hS 0).2.2.2 t
  have hH (t : ℝ) : HasDerivAt D (H t) t := by
    convert ((hP t).const_mul (R 0)).sub ((hS 1).2.2.2 t) using 1
    unfold H
    ring
  have hJ (t : ℝ) : HasDerivAt H (J t) t := by
    convert (((hT t).const_mul (R 0)).sub ((hP t).const_mul (R 1))).add ((hS 2).2.2.2 t) using 1
    unfold J
    ring
  let MD := R 0*c₀+U 1
  let MH := R 0*c₁+R 1*c₀+U 2
  let MJ := R 0*c₂+R 1*c₁+R 2*c₀+U 3
  let KJ := R 0*k₂+R 1*k₁+R 2*k₀+(U 4+U 3*B)
  have hMH : 0 ≤ MH := by unfold MH; positivity [hR 0,hR 1,hU 2]
  have hMJ : 0 ≤ MJ := by unfold MJ; positivity [hR 0,hR 1,hR 2,hU 3]
  have hKJ : 0 ≤ KJ := by unfold KJ; positivity [hR 0,hR 1,hR 2,hU 3,hU 4]
  have hDB (t : ℝ) : |D t| ≤ MD := by
    unfold D MD
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (hR 0),abs_of_nonneg (hρB t).1,abs_of_nonneg ((hS 1).2.1 t).1]
    exact add_le_add (mul_le_mul_of_nonneg_left (hρB t).2 (hR 0)) ((hS 1).2.1 t).2
  have hHB (t : ℝ) : |H t| ≤ MH := by
    have h := abs_four_term_le (R 0*P t) (R 1*ρ t) (S 2 t) 0
    simp only [sub_zero,abs_zero,add_zero,abs_mul,abs_of_nonneg (hR 0),abs_of_nonneg (hR 1),
      abs_of_nonneg (hρB t).1,abs_of_nonneg ((hS 2).2.1 t).1] at h
    exact h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hPB t) (hR 0))
      (mul_le_mul_of_nonneg_left (hρB t).2 (hR 1))) ((hS 2).2.1 t).2)
  have hJB (t : ℝ) : |J t| ≤ MJ := by
    unfold J MJ
    refine (abs_four_term_le _ _ _ _).trans ?_
    simp only [abs_mul,abs_of_nonneg (hR 0),abs_of_nonneg (hR 1),abs_of_nonneg (hR 2),
      abs_of_nonneg (hρB t).1,abs_of_nonneg ((hS 3).2.1 t).1]
    exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hTB t) (hR 0))
      (mul_le_mul_of_nonneg_left (hPB t) (hR 1))) (mul_le_mul_of_nonneg_left (hρB t).2 (hR 2)))
      ((hS 3).2.1 t).2
  have hJL (s t : ℝ) : |J s-J t| ≤ KJ*|s-t| := by
    rw [show J s-J t = R 0*(T s-T t)-R 1*(P s-P t)+R 2*(ρ s-ρ t)-(S 3 s-S 3 t) by unfold J; ring]
    refine (abs_four_term_le _ _ _ _).trans ?_
    simp only [abs_mul,abs_of_nonneg (hR 0),abs_of_nonneg (hR 1),abs_of_nonneg (hR 2)]
    refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hTL s t) (hR 0))
      (mul_le_mul_of_nonneg_left (hPL s t) (hR 1))) (mul_le_mul_of_nonneg_left (hρL s t) (hR 2)))
      ((hS 3).2.2.1 s t)).trans_eq ?_
    unfold KJ
    ring
  have hJC : Continuous J := by
    apply LipschitzWith.continuous (K := KJ.toNNReal)
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.coe_toNNReal _ hKJ,Real.dist_eq,Real.dist_eq]
    exact hJL s t
  have hDM : Measurable D := (continuous_iff_continuousAt.mpr fun t ↦ (hH t).continuousAt).measurable
  have hHM : Measurable H := (continuous_iff_continuousAt.mpr fun t ↦ (hJ t).continuousAt).measurable
  have hSM : Measurable (S 0) := (continuous_iff_continuousAt.mpr fun t ↦ (hD t).continuousAt).measurable
  have hDL := lipschitzWith_of_abs_derivative_le hMH hH hHB
  have hHL := lipschitzWith_of_abs_derivative_le hMJ hJ hJB
  have hDL₀ : 0 ≤ U 1+U 0*B := add_nonneg (hU 1) (mul_nonneg (hU 0) hB)
  have hSL : LipschitzWith (U 1+U 0*B).toNNReal (S 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.coe_toNNReal _ hDL₀,Real.dist_eq,Real.dist_eq]
    exact (hS 0).2.2.1 s t
  have hMap : μ.map X = volume.withDensity (fun t ↦ ENNReal.ofReal (g 0 t)) := by
    have he : X = fun f ↦ (unitIntervalSineCoordinate 8 f)^2+(unitIntervalSineCoordinate 9 f)^2 := by
      funext f
      change poissonSwitchBridgeEnergyPartialSum (8+2) f-poissonSwitchBridgeEnergyPartialSum 8 f = _
      simp only [poissonSwitchBridgeEnergyPartialSum,Finset.sum_range_add,add_sub_cancel_left]
      simp [Finset.sum_range_succ]
    unfold g
    rw [he,gaussianPairSquaredNormDensityPower_zero]
    exact poissonSwitchBrownianBridgePathLaw_map_sineCoordinateSquarePair (by decide : (8:ℕ) ≠ 9)
  have hProbX : IsProbabilityMeasure (μ.map X) :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hT10 (s t : ℝ) :
      (μ.map (poissonSwitchBridgeEnergyPartialSum 10)).real (Ioi s) -
          (μ.map (poissonSwitchBridgeEnergyPartialSum 10)).real (Ioi t) = ∫ u in s..t, S 0 u := by
    have hTX := measureReal_Ioi_sub_Ioi_eq_intervalIntegral_of_withDensity hMap (hg 0)
      (fun t ↦ (hgB 0 t).1) (fun t ↦ (hgB 0 t).2)
    have he : (fun f ↦ X f+Y f) = poissonSwitchBridgeEnergyPartialSum 10 := by funext f; unfold X; ring
    have hInd : IndepFun X Y μ := (indepFun_poissonSwitchBridgeEnergyPartialSum_block 8 2).symm
    have hh := measureReal_map_add_Ioi_sub_Ioi_eq_intervalIntegral_of_indepFun hX hY hInd (hg 0)
      (fun t ↦ (hgB 0 t).1) (fun t ↦ (hgB 0 t).2) hTX s t
    dsimp only at hh
    rwa [he] at hh
  let shift (Z : Ω → ℝ) (F : ℝ → ℝ) (t : ℝ) := ∫ f, F (t-Z f) ∂μ
  have hShift {Z : Ω → ℝ} (hZ : Measurable Z) {G G' : ℝ → ℝ} {M : ℝ} {L : ℝ≥0}
      (hG : Measurable G) (hG' : Measurable G') (hL : LipschitzWith L G) (hGB : ∀ t, |G t| ≤ M)
      (hDiff : ∀ t, HasDerivAt G (G' t) t) (t : ℝ) :
      HasDerivAt (shift Z G) (shift Z G' t) t := by
    have hI : Integrable (fun f ↦ G (t-Z f)) μ :=
      Integrable.of_bound (hG.comp (measurable_const.sub hZ)).aestronglyMeasurable M
        (ae_of_all _ fun f ↦ by rw [Real.norm_eq_abs]; exact hGB _)
    exact hasDerivAt_integral_shift_of_lipschitz hZ hG hG' hL t hI (ae_of_all _ fun f ↦ hDiff (t-Z f))
  have hSB (t : ℝ) : |S 0 t| ≤ U 0 := by rw [abs_of_nonneg ((hS 0).2.1 t).1]; exact ((hS 0).2.1 t).2
  let M := MD+MH+MJ
  let K := MH+MJ+KJ
  have hMD : 0 ≤ MD := by unfold MD; positivity [hR 0,hU 1]
  have hM : 0 ≤ M := by unfold M; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hBM {G : ℝ → ℝ} {b : ℝ} (hG : ∀ t, |G t| ≤ b) (hb : b ≤ M)
      (Z : Ω → ℝ) (t : ℝ) : |shift Z G t| ≤ M := by
    rw [← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (μ := μ)
      (ae_of_all _ fun f ↦ show ‖G (t-Z f)‖ ≤ M by rw [Real.norm_eq_abs]; exact (hG _).trans hb)
    simpa only [probReal_univ,mul_one] using h
  have hBnd (Z : Ω → ℝ) (t : ℝ) :
      |shift Z D t| ≤ M ∧ |shift Z H t| ≤ M ∧ |shift Z J t| ≤ M :=
    ⟨hBM hDB (by unfold M; linarith) Z t,hBM hHB (by unfold M; linarith) Z t,
      hBM hJB (by unfold M; linarith) Z t⟩
  have hLipD (s t : ℝ) : |D s-D t| ≤ K*|s-t| := by
    have h := hDL.dist_le_mul s t
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ hMH] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by unfold K; linarith) (abs_nonneg _))
  have hLipH (s t : ℝ) : |H s-H t| ≤ K*|s-t| := by
    have h := hHL.dist_le_mul s t
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ hMJ] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by unfold K; linarith) (abs_nonneg _))
  have hLipJ (s t : ℝ) : |J s-J t| ≤ K*|s-t| :=
    (hJL s t).trans (mul_le_mul_of_nonneg_right (by unfold K; linarith) (abs_nonneg _))
  have hLip {Z : Ω → ℝ} (hZ : Measurable Z) (s t : ℝ) :
      |shift Z D s-shift Z D t| ≤ K*|s-t| ∧ |shift Z H s-shift Z H t| ≤ K*|s-t| ∧
        |shift Z J s-shift Z J t| ≤ K*|s-t| :=
    ⟨abs_integral_shift_sub_le_of_abs_bound hZ hDM hDB hLipD s t,
      abs_integral_shift_sub_le_of_abs_bound hZ hHM hHB hLipH s t,
      abs_integral_shift_sub_le_of_abs_bound hZ hJC.measurable hJB hLipJ s t⟩
  have hTail {Z : Ω → ℝ} (hZ : Measurable Z) {E : Ω → ℝ}
      (hInd : IndepFun (poissonSwitchBridgeEnergyPartialSum 10) Z μ)
      (hE : (fun f ↦ poissonSwitchBridgeEnergyPartialSum 10 f+Z f) = E)
      (s t : ℝ) : (μ.map E).real (Ioi s)-(μ.map E).real (Ioi t) = ∫ u in s..t, shift Z (S 0) u := by
    have hh := measureReal_map_add_Ioi_sub_Ioi_eq_intervalIntegral_of_indepFun h10 hZ hInd hSM
      (fun t ↦ ((hS 0).2.1 t).1) (fun t ↦ ((hS 0).2.1 t).2) hT10 s t
    dsimp only at hh
    rwa [hE] at hh
  let V₀ := 2*U 0
  let V₁ := R 0*L₁+2*U 1
  let V₂ := (R 0*L₁+R 1*L₁)+2*U 2
  let V₃ := ((R 0*L₁+R 1*L₁)+R 2*L₁)+2*U 3
  let V := V₀+V₁+V₂+V₃
  have hV₀ : 0 ≤ V₀ := by unfold V₀; positivity [hU 0]
  have hV₁ : 0 ≤ V₁ := by unfold V₁; positivity [hR 0,hU 1]
  have hV₂ : 0 ≤ V₂ := by unfold V₂; positivity [hR 0,hR 1,hU 2]
  have hV₃ : 0 ≤ V₃ := by unfold V₃; positivity [hR 0,hR 1,hR 2,hU 3]
  have hV : 0 ≤ V := by unfold V; positivity
  have hv (i : ℕ) : v i ≠ 0 := (Real.toNNReal_pos.mpr (poissonSwitchBridgeSineVariance_pos i)).ne'
  have hSU (j : ℕ) : IntegrableTranslationBound (S j) (2*U j) :=
    (integrableTranslationBound_gaussianPairSquaredNormDensityPower (hv 8) (hv 9) j).integral_shift μ hY
  have hDV : IntegrableTranslationBound D V := by
    have h := (hρU.const_mul (R 0)).sub (hSU 1)
    rw [abs_of_nonneg (hR 0)] at h
    exact h.mono (show V₁ ≤ V by unfold V; linarith)
  have hHV : IntegrableTranslationBound H V := by
    have h := ((hPU.const_mul (R 0)).sub (hρU.const_mul (R 1))).add (hSU 2)
    rw [abs_of_nonneg (hR 0),abs_of_nonneg (hR 1)] at h
    exact h.mono (show V₂ ≤ V by unfold V; linarith)
  have hJV : IntegrableTranslationBound J V := by
    have h := (((hTU.const_mul (R 0)).sub (hPU.const_mul (R 1))).add (hρU.const_mul (R 2))).sub (hSU 3)
    rw [abs_of_nonneg (hR 0),abs_of_nonneg (hR 1),abs_of_nonneg (hR 2)] at h
    exact h.mono (show V₃ ≤ V by unfold V; linarith)
  have hVShift {Z : Ω → ℝ} (hZ : Measurable Z) :
      IntegrableTranslationBound (shift Z (S 0)) V ∧ IntegrableTranslationBound (shift Z D) V ∧
        IntegrableTranslationBound (shift Z H) V ∧ IntegrableTranslationBound (shift Z J) V :=
      ⟨((hSU 0).mono (show V₀ ≤ V by unfold V; linarith)).integral_shift μ hZ,
        hDV.integral_shift μ hZ,hHV.integral_shift μ hZ,hJV.integral_shift μ hZ⟩
  let E := unitIntervalPathEnergy
  let ZLimit (f : Ω) := E f-poissonSwitchBridgeEnergyPartialSum 10 f
  have hZLimit : Measurable ZLimit := continuous_unitIntervalPathEnergy.measurable.sub h10
  have hELimit : (fun f ↦ poissonSwitchBridgeEnergyPartialSum 10 f+ZLimit f) = E := by
    funext f
    unfold ZLimit
    ring
  refine ⟨M,K,V,hM,hK,hV,shift ZLimit (S 0),shift ZLimit D,shift ZLimit H,shift ZLimit J,
    hShift hZLimit hSM hDM hSL hSB hD,hShift hZLimit hDM hHM hDL hDB hH,
    hShift hZLimit hHM hJC.measurable hHL hHB hJ,hBnd ZLimit,hLip hZLimit,hVShift hZLimit,
    hTail hZLimit (indepFun_poissonSwitchBridgeEnergyPartialSum_remainder 10) hELimit,?_⟩
  intro N hN
  let Z (f : Ω) := poissonSwitchBridgeEnergyPartialSum N f-poissonSwitchBridgeEnergyPartialSum 10 f
  let A (f : Ω) := E f-poissonSwitchBridgeEnergyPartialSum N f
  have hZ : Measurable Z := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable.sub h10
  have hInd : IndepFun (poissonSwitchBridgeEnergyPartialSum 10) Z μ := by
    have hh := indepFun_poissonSwitchBridgeEnergyPartialSum_block 10 (N-10)
    rwa [Nat.add_sub_of_le hN] at hh
  have hE : (fun f ↦ poissonSwitchBridgeEnergyPartialSum 10 f+Z f) = poissonSwitchBridgeEnergyPartialSum N := by
    funext f
    unfold Z
    ring
  refine ⟨shift Z (S 0),shift Z D,shift Z H,shift Z J,
    hShift hZ hSM hDM hSL hSB hD,hShift hZ hDM hHM hDL hDB hH,
    hShift hZ hHM hJC.measurable hHL hHB hJ,hBnd Z,hLip hZ,hVShift hZ,
    hTail hZ hInd hE,?_⟩
  refine ⟨?_,?_⟩
  · intro t
    have hControl {G : ℝ → ℝ} {b : ℝ}
        (hG : Measurable G) (hGB : ∀ t, |G t| ≤ b) (hGL : ∀ s t, |G s-G t| ≤ K*|s-t|) :
        |shift Z G t-shift ZLimit G t| ≤ K*poissonSwitchBridgeEnergyOmittedMean N := by
      have hI {Z' : Ω → ℝ} (hZ' : Measurable Z') : Integrable (fun f ↦ G (t-Z' f)) μ :=
        Integrable.of_bound (hG.comp (measurable_const.sub hZ')).aestronglyMeasurable b
          (ae_of_all _ fun f ↦ by rw [Real.norm_eq_abs]; exact hGB _)
      have hA : Integrable A μ :=
        (memLp_two_and_variance_poissonSwitchBridgeEnergy_remainder N).1.integrable (by norm_num)
      unfold shift
      rw [← integral_sub (hI hZ) (hI hZLimit),← integral_poissonSwitchBridgeEnergy_remainder_eq_omittedMean N,
        ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans
        (integral_mono ((hI hZ).sub (hI hZLimit)).abs (hA.const_mul K) fun f ↦ ?_)
      have he : (t-Z f)-(t-ZLimit f) = A f := by unfold Z ZLimit A; ring
      have hA₀ : 0 ≤ A f := sub_nonneg.mpr (poissonSwitchBridgeEnergyPartialSum_le N f)
      simpa only [he,abs_of_nonneg hA₀,Pi.sub_apply] using hGL (t-Z f) (t-ZLimit f)
    exact ⟨hControl hDM hDB hLipD,hControl hHM hHB hLipH,hControl hJC.measurable hJB hLipJ⟩
  · have hA : Integrable A μ :=
      (memLp_two_and_variance_poissonSwitchBridgeEnergy_remainder N).1.integrable (by norm_num)
    have he (f : Ω) : |Z f-ZLimit f| = A f := by
      have he' : Z f-ZLimit f = -A f := by unfold Z ZLimit A; ring
      rw [he',abs_neg,abs_of_nonneg (sub_nonneg.mpr (poissonSwitchBridgeEnergyPartialSum_le N f))]
    have hYZ : Integrable (fun f ↦ |Z f-ZLimit f|) μ := by
      simp_rw [he]
      exact hA
    have hVBounds {F : ℝ → ℝ} (hF : IntegrableTranslationBound F V) :
        (∫ t, |shift Z F t-shift ZLimit F t|) ≤ V*poissonSwitchBridgeEnergyOmittedMean N := by
      have h := hF.integral_abs_shift_sub_le μ hZ hZLimit hYZ
      simp_rw [he] at h
      exact h.trans_eq (congrArg (V*·) (integral_poissonSwitchBridgeEnergy_remainder_eq_omittedMean N))
    exact ⟨hVBounds hDV,hVBounds hHV,hVBounds hJV⟩

theorem exists_thrice_smooth_density_poissonSwitchBridgeEnergy_and_partialSums_with_bounds :
    ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧
      ∃ gLimit DLimit HLimit JLimit : ℝ → ℝ,
        (∀ t, HasDerivAt gLimit (DLimit t) t) ∧
        (∀ t, HasDerivAt DLimit (HLimit t) t) ∧
        (∀ t, HasDerivAt HLimit (JLimit t) t) ∧
        (∀ t, |DLimit t| ≤ M ∧ |HLimit t| ≤ M ∧ |JLimit t| ≤ M) ∧
        (∀ s t, |DLimit s-DLimit t| ≤ K*|s-t| ∧ |HLimit s-HLimit t| ≤ K*|s-t| ∧
          |JLimit s-JLimit t| ≤ K*|s-t|) ∧
        (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          unitIntervalPathEnergy).real (Ioi s) -
          ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
            unitIntervalPathEnergy).real (Ioi t) = ∫ u in s..t, gLimit u) ∧
        ∀ N : ℕ, 10 ≤ N → ∃ g D H J : ℝ → ℝ,
          (∀ t, HasDerivAt g (D t) t) ∧
          (∀ t, HasDerivAt D (H t) t) ∧
          (∀ t, HasDerivAt H (J t) t) ∧
          (∀ t, |D t| ≤ M ∧ |H t| ≤ M ∧ |J t| ≤ M) ∧
          (∀ s t, |D s-D t| ≤ K*|s-t| ∧ |H s-H t| ≤ K*|s-t| ∧ |J s-J t| ≤ K*|s-t|) ∧
          (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
            (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi s) -
            ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
              (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi t) = ∫ u in s..t, g u) ∧
          ∀ t, |D t-DLimit t| ≤ K*poissonSwitchBridgeEnergyOmittedMean N ∧
            |H t-HLimit t| ≤ K*poissonSwitchBridgeEnergyOmittedMean N ∧
            |J t-JLimit t| ≤ K*poissonSwitchBridgeEnergyOmittedMean N := by
  obtain ⟨M,K,V,hM,hK,_,g,D,H,J,hD,hH,hJ,hB,hL,_,hT,hAll⟩ :=
    exists_thrice_smooth_density_poissonSwitchBridgeEnergy_and_partialSums_with_translationBounds
  refine ⟨M,K,hM,hK,g,D,H,J,hD,hH,hJ,hB,hL,hT,?_⟩
  intro N hN
  obtain ⟨gN,DN,HN,JN,hDN,hHN,hJN,hBN,hLN,_,hTN,hBnd,_,_,_⟩ := hAll N hN
  exact ⟨gN,DN,HN,JN,hDN,hHN,hJN,hBN,hLN,hTN,hBnd⟩

theorem exists_thrice_smooth_density_poissonSwitchBridgeEnergy_and_partialSums :
    ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧
      ∃ gLimit DLimit HLimit JLimit : ℝ → ℝ,
        (∀ t, HasDerivAt gLimit (DLimit t) t) ∧
        (∀ t, HasDerivAt DLimit (HLimit t) t) ∧
        (∀ t, HasDerivAt HLimit (JLimit t) t) ∧
        (∀ t, |JLimit t| ≤ M) ∧
        (∀ s t, |JLimit s-JLimit t| ≤ K*|s-t|) ∧
        (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          unitIntervalPathEnergy).real (Ioi s) -
          ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
            unitIntervalPathEnergy).real (Ioi t) = ∫ u in s..t, gLimit u) ∧
        ∀ N : ℕ, 10 ≤ N → ∃ g D H J : ℝ → ℝ,
          (∀ t, HasDerivAt g (D t) t) ∧
          (∀ t, HasDerivAt D (H t) t) ∧
          (∀ t, HasDerivAt H (J t) t) ∧
          (∀ t, |J t| ≤ M) ∧
          (∀ s t, |J s-J t| ≤ K*|s-t|) ∧
          (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
            (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi s) -
            ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
              (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi t) = ∫ u in s..t, g u) ∧
          ∀ t, |J t-JLimit t| ≤ K*poissonSwitchBridgeEnergyOmittedMean N := by
  obtain ⟨M,K,hM,hK,g,D,H,J,hD,hH,hJ,hB,hL,hT,hAll⟩ :=
    exists_thrice_smooth_density_poissonSwitchBridgeEnergy_and_partialSums_with_bounds
  refine ⟨M,K,hM,hK,g,D,H,J,hD,hH,hJ,fun t ↦ (hB t).2.2,fun s t ↦ (hL s t).2.2,hT,?_⟩
  intro N hN
  obtain ⟨gN,DN,HN,JN,hDN,hHN,hJN,hBN,hLN,hTN,hBnd⟩ := hAll N hN
  exact ⟨gN,DN,HN,JN,hDN,hHN,hJN,fun t ↦ (hBN t).2.2,fun s t ↦ (hLN s t).2.2,hTN,fun t ↦ (hBnd t).2.2⟩

theorem exists_thrice_smooth_density_poissonSwitchBridgeEnergyPartialSum :
    ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧ ∀ N : ℕ, 10 ≤ N →
      ∃ g D H J : ℝ → ℝ,
        (∀ t, HasDerivAt g (D t) t) ∧
        (∀ t, HasDerivAt D (H t) t) ∧
        (∀ t, HasDerivAt H (J t) t) ∧
        (∀ t, |J t| ≤ M) ∧
        (∀ s t, |J s-J t| ≤ K*|s-t|) ∧
        ∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi s) -
          ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
            (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi t) = ∫ u in s..t, g u := by
  obtain ⟨M,K,hM,hK,_,_,_,_,_,_,_,_,_,_,h⟩ :=
    exists_thrice_smooth_density_poissonSwitchBridgeEnergy_and_partialSums
  refine ⟨M,K,hM,hK,fun N hN ↦ ?_⟩
  obtain ⟨g,D,H,J,hD,hH,hJ,hB,hL,hT,_⟩ := h N hN
  exact ⟨g,D,H,J,hD,hH,hJ,hB,hL,hT⟩

end NHBandPoisson.PlanarPoissonSample
