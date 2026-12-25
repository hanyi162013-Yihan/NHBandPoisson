module

public import NHBandPoisson.PinnedRingGibbsSublinearWidthLimit
public import NHBandPoisson.SmallEnergyEigenlineBridge

/-! The sublinear ring comparison gives the bridge and mass observations
for true pointwise eigenline laws at and near the origin. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

open PlanarPoissonSample

theorem tendsto_positiveRingReferenceInterpolatedPathLaw_of_sublinearWidth
    (z : ℂ) (hBulk : ‖z‖ ^ 2 < 1)
    (k W : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (a : ∀ n, Fin (W n)) (hW : ∀ n, 31 ≤ W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/(W n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (positiveRingReferenceProbabilityLaw (k n) (a n) z hBulk (hW n)).map
      (ringIncrementPathReadout (k n+1) (Real.sqrt ((W n:ℝ)/((k n+1:ℕ):ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw (‖z‖ ^ 2) (sq_nonneg ‖z‖) hBulk)) := by
  let q := ‖z‖ ^ 2
  let δ := 1-q
  let H (n : ℕ) (y : RingIncrements (k n+1)) := Real.log (positiveRingReference (a n) z y)
  have hq : 0 ≤ q := sq_nonneg _
  have hδ : 0 < δ := sub_pos.mpr hBulk
  have hδ' : δ ≤ 1 := sub_le_self _ hq
  have hBulk' : q ≤ 1-δ := by unfold δ; linarith
  have hW₁ (n : ℕ) : (31:ℝ) ≤ W n := by exact_mod_cast hW n
  have hWp (n : ℕ) : 0 < (W n:ℝ) := by linarith [hW₁ n]
  have hExp (n : ℕ) : Real.exp 1 ≤ W n := Real.exp_one_lt_three.le.trans (by linarith [hW₁ n])
  have hGap (n : ℕ) : (15:ℝ) < (W n:ℝ)/2 := by linarith [hW₁ n]
  have hH (n : ℕ) : Measurable (H n) := (continuous_log_positiveRingReference (a n) z).measurable
  have hLip (n : ℕ) := log_positiveRingReference_sub_le (n:=k n) (a n) z
  let hFin (n : ℕ) := gibbsWeight_lintegral_ne_top (k n) hq hBulk.le (hWp n).le (hGap n) (hH n) (hLip n)
  have hTV := tendsto_tvDist_pinnedRingGibbsProbabilityLaw_zero_of_sublinearWidth
    hq hδ hδ' hBulk' (by norm_num : (0:ℝ) ≤ 15)
    k hk (fun n ↦ (W n:ℝ)) hExp hWidth hGap H hH hLip hFin hScale
  exact tendsto_ringIncrementPathReadout_of_totalVariation hq hBulk k hK (fun n ↦ (W n:ℝ)) hWp _ hTV

theorem tendsto_originPinnedIncrement_tvDist_quadratic_zero_of_sublinearWidth
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hW : ∀ n, 65 ≤ m n + 2)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist (originPinnedIncrementProbabilityLaw (m n) (k n) (hk n) : Measure (RingIncrements (k n + 1)))
      (quadraticRingGaussianIncrementLaw 0 (m n + 2 : ℕ) (k n) : Measure (RingIncrements (k n + 1)))) atTop (𝓝 0) := by
  let W (n : ℕ) : ℝ := (m n + 2 : ℕ)
  let H (n : ℕ) := originRingLogPrefactor (m n) (k n)
  have hW₁ (n : ℕ) : (65 : ℝ) ≤ W n := by
    unfold W
    exact_mod_cast hW n
  have hGap (n : ℕ) : (32 : ℝ) < W n / 2 := by linarith only [hW₁ n]
  have hH (n : ℕ) : Measurable (H n) := measurable_originRingLogPrefactor _ _
  have hLip (n : ℕ) := log_ringJacobianPrefactor_zero_sub_le (m n) (k n) (by have := hk n; omega)
  let hFin (n : ℕ) := gibbsWeight_lintegral_ne_top (k n) (le_refl (0 : ℝ)) (by norm_num)
    (by linarith only [hW₁ n] : 0 ≤ W n) (hGap n) (hH n) (hLip n)
  refine (tendsto_tvDist_pinnedRingGibbsProbabilityLaw_zero_of_sublinearWidth
    (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) < 1) le_rfl (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 32) k (fun n ↦ by have := hk n; omega) W
    (fun n ↦ Real.exp_one_lt_three.le.trans (by linarith only [hW₁ n]))
    hWidth hGap H hH hLip hFin hScale).congr ?_
  intro n
  rw [originPinnedIncrementProbabilityLaw_eq_gibbs _ _ (hk n) (hFin n)]

theorem tendsto_originPinnedIncrementInterpolatedPathLaw_of_sublinearWidth
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hW : ∀ n, 65 ≤ m n + 2)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (originPinnedIncrementProbabilityLaw (m n) (k n) (hk n)).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one)) :=
  tendsto_ringIncrementPathReadout_of_totalVariation le_rfl zero_lt_one k hK
    (fun n ↦ ((m n + 2 : ℕ) : ℝ)) (fun n ↦ by positivity) _
    (tendsto_originPinnedIncrement_tvDist_quadratic_zero_of_sublinearWidth m k hk hW hWidth hScale)

theorem tendsto_originEigenlineInterpolatedLogMassPathLaw_of_sublinearWidth
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hW : ∀ n, 65 ≤ m n + 2)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (left : Bool) :
    Tendsto (fun n ↦ (if left then leftEigenlineIncrementLaw (m n) (k n) (hk n) 0
        else rightEigenlineIncrementLaw (m n) (k n) (hk n) 0).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one)) := by
  simp only [leftEigenlineIncrementLaw_eq_right_conj, map_zero, ite_self,
    rightEigenlineIncrementLaw_eq_profile _ _ _ 0 (by simp)]
  exact tendsto_originPinnedIncrementInterpolatedPathLaw_of_sublinearWidth m k hk hK hW hWidth hScale

theorem tendsto_pointwisePinnedIncrement_tvDist_quadratic_zero_of_smallEnergy_sublinearWidth
    {N : ℕ} (hN : 0 < N)
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1)
    (hz : ∀ n, ‖z n‖ ≤ 1)
    (hSmall : ∀ n, 3 * ((m n + 2 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ N)
    (hGap : ∀ n, 32 + 16 * (N : ℝ) < ((m n + 2 : ℕ) : ℝ) / 2)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist
      (pointwisePinnedIncrementProbabilityLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n + 1)))
      (quadraticRingGaussianIncrementLaw 0 (m n + 2 : ℕ) (k n) : Measure (RingIncrements (k n + 1)))) atTop (𝓝 0) := by
  let W (n : ℕ) : ℝ := (m n + 2 : ℕ)
  let H (n : ℕ) := smallEnergyRingLogPrefactor (m n) (k n) (z n)
  let L := 32 + 16 * (N : ℝ)
  have hL : 0 ≤ L := by unfold L; positivity
  have hW (n : ℕ) : Real.exp 1 ≤ W n := by
    have hh : L < W n / 2 := hGap n
    have hl : 32 ≤ L := le_add_of_nonneg_right (by positivity)
    exact Real.exp_one_lt_three.le.trans (by linarith only [hh, hl])
  have hH (n : ℕ) : Measurable (H n) := measurable_smallEnergyRingLogPrefactor _ _ _
  have hLip (n : ℕ) := smallEnergyRingLogPrefactor_sub_le (m n) (k n) (by have := hk n; omega)
    (z n) (hz n) hN (hSmall n)
  let hFin (n : ℕ) := gibbsWeight_lintegral_ne_top (k n) (le_refl (0 : ℝ)) (by norm_num)
    ((Real.exp_pos _).le.trans (hW n)) (hGap n) (hH n) (hLip n)
  refine (tendsto_tvDist_pinnedRingGibbsProbabilityLaw_zero_of_sublinearWidth
    (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) < 1) le_rfl (by norm_num)
    hL k (fun n ↦ by have := hk n; omega) W hW hWidth hGap H hH hLip hFin hScale).congr ?_
  intro n
  rw [pointwisePinnedIncrementProbabilityLaw_eq_gibbs_of_weight _ _ (hk n) _ (hz n) (hH n)
    (ringProfileWeight_eq_smallEnergyGibbsWeight _ _ (by have := hk n; omega) (z n) (hz n)) (hFin n)]

theorem tendsto_rightEigenlineInterpolatedLogMassPathLaw_of_smallEnergy_sublinearWidth
    {N : ℕ} (hN : 0 < N)
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1)
    (hSmall : ∀ n, 3 * ((m n + 2 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ N)
    (hGap : ∀ n, 32 + 16 * (N : ℝ) < ((m n + 2 : ℕ) : ℝ) / 2)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one)) := by
  apply tendsto_ringIncrementPathReadout_of_totalVariation le_rfl zero_lt_one k hK
    (fun n ↦ ((m n + 2 : ℕ) : ℝ)) (fun n ↦ by positivity)
  simpa only [rightEigenlineIncrementLaw_eq_profile _ _ (hk _) _ (hz _)] using
    tendsto_pointwisePinnedIncrement_tvDist_quadratic_zero_of_smallEnergy_sublinearWidth hN m k z hk hz hSmall hGap hWidth hScale

theorem tendsto_leftEigenlineInterpolatedLogMassPathLaw_of_smallEnergy_sublinearWidth
    {N : ℕ} (hN : 0 < N)
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1)
    (hSmall : ∀ n, 3 * ((m n + 2 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ N)
    (hGap : ∀ n, 32 + 16 * (N : ℝ) < ((m n + 2 : ℕ) : ℝ) / 2)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one)) := by
  have hnorm (n : ℕ) : ‖Complex.conjCLE (z n)‖ = ‖z n‖ := Complex.norm_conj _
  simpa only [leftEigenlineIncrementLaw_eq_right_conj] using
    tendsto_rightEigenlineInterpolatedLogMassPathLaw_of_smallEnergy_sublinearWidth hN m k (fun n ↦ Complex.conjCLE (z n))
      hk hK (fun n ↦ by rw [hnorm]; exact hz n)
      (fun n ↦ by rw [hnorm]; exact hSmall n) hGap hWidth hScale

theorem tendsto_originLogMassRangeLaw_of_sublinearWidth
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hW : ∀ n, 65 ≤ m n + 2)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (originPinnedIncrementProbabilityLaw (m n) (k n) (hk n)).map
      (fun y ↦ Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)) * ringLogMassRange y))
      atTop (𝓝 (quadraticRingBridgeRangeLaw 0 le_rfl zero_lt_one)) :=
  tendsto_ringLogMassRangeLaw_of_path (fun n ↦ Nat.zero_lt_succ (k n)) (fun _ ↦ Real.sqrt_nonneg _)
    (tendsto_originPinnedIncrementInterpolatedPathLaw_of_sublinearWidth m k hk hK hW hWidth hScale)

theorem tendsto_originLogMassRangeTail_of_sublinearWidth
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hW : ∀ n, 65 ≤ m n + 2)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n ↦ ((originPinnedIncrementProbabilityLaw (m n) (k n) (hk n)).map
      (fun y ↦ Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)) * ringLogMassRange y) :
        Measure ℝ).real (Ioi x))
      atTop (𝓝 (poissonSwitchBridgeKuiperTail (x / quadraticRingBridgeScale 0))) :=
  tendsto_measureReal_quadraticRingBridgeRangeLaw_tail le_rfl zero_lt_one
    (tendsto_originLogMassRangeLaw_of_sublinearWidth m k hk hK hW hWidth hScale) x

theorem tendsto_originBlockMassFluctuationLaw_of_sublinearWidth
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hW : ∀ n, 65 ≤ m n + 2)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (originPinnedIncrementProbabilityLaw (m n) (k n) (hk n)).map
      (ringBlockMassFluctuationReadout (k n + 1) (Real.sqrt (((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ))) ∘
        ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))))
      atTop (𝓝 (quadraticRingCenteredBridgeLaw 0 le_rfl zero_lt_one)) := by
  let W (n : ℕ) : ℝ := (m n + 2 : ℕ)
  have hW₁ (n : ℕ) : (65 : ℝ) ≤ W n := by
    unfold W
    exact_mod_cast hW n
  have hWp (n : ℕ) : 0 < W n := by linarith only [hW₁ n]
  have hSmall : Tendsto (fun n ↦ Real.sqrt (((k n + 1 : ℕ) : ℝ) / W n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hScale
  exact tendsto_ringBlockMassFluctuationLaw_of_path (fun n ↦ Nat.zero_lt_succ (k n))
    (fun n ↦ Real.sqrt_pos.mpr (div_pos (by positivity) (hWp n))) hSmall
    (tendsto_originPinnedIncrementInterpolatedPathLaw_of_sublinearWidth m k hk hK hW hWidth hScale)

theorem tendsto_originScaledBlockMass_of_sublinearWidth
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hW : ∀ n, 65 ≤ m n + 2)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (j : ∀ n, Fin (k n + 1)) :
    Tendsto (fun n ↦ (originPinnedIncrementProbabilityLaw (m n) (k n) (hk n)).map
      (fun y ↦ Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)) *
        (((k n + 1 : ℕ) : ℝ) * normalizedProfileBlockMass ((pinnedIncrementEquiv (k n)).symm y) (j n) - 1)))
      atTop (𝓝 (⟨gaussianReal 0 (1 / 8 : ℝ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  simpa only [sub_zero, mul_one] using tendsto_scaledBlockMass_of_fluctuationLaw
    (q := 0) le_rfl zero_lt_one k (fun n ↦ ((m n + 2 : ℕ) : ℝ)) (fun n ↦ by positivity) _
    (tendsto_originBlockMassFluctuationLaw_of_sublinearWidth m k hk hK hW hWidth hScale) j

end NHBandPoisson
