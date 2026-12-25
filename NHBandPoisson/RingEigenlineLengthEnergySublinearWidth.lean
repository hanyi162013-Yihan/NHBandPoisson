module

public import NHBandPoisson.RingEigenlineSublinearWidth
public import NHBandPoisson.UniformShrinkingEnergyEigenlineBridge

/-! The actual ring eigenline bridge at sublinear length holds uniformly
over disks whose squared radius times the ring length tends to zero. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_pointwisePinnedIncrement_tvDist_quadratic_zero_of_length_mul_energy_sublinearWidth
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hz : ∀ n, ‖z n‖ ≤ 1)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist
      (pointwisePinnedIncrementProbabilityLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n + 1)))
      (quadraticRingGaussianIncrementLaw 0 (m n + 2 : ℕ) (k n) : Measure (RingIncrements (k n + 1)))) atTop (𝓝 0) := by
  let W (n : ℕ) : ℝ := (m n + 2 : ℕ)
  let q (n : ℕ) := ‖z n‖ ^ 2
  let L (n : ℕ) := 44 + 24 * Real.sqrt (3 * W n) * ‖z n‖
  let H (n : ℕ) (y : RingIncrements (k n + 1)) := Real.log (ringJacobianPrefactor (m n) (k n) (z n) y).toReal
  have hW (n : ℕ) : 0 < W n := by unfold W; positivity
  have hq (n : ℕ) : 0 ≤ q n := sq_nonneg _
  have hL (n : ℕ) : 0 ≤ L n := by unfold L; positivity
  have hqLim : Tendsto q atTop (𝓝 0) :=
    squeeze_zero hq (fun n ↦ le_mul_of_one_le_left (hq n) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (k n)))) hEnergy
  have hqBulk : ∀ᶠ n in atTop, q n ≤ 1 - (1 / 2 : ℝ) :=
    (hqLim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 - 1 / 2))).mono (fun _ hn ↦ hn.le)
  have hSlope : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * L n ^ 2 / W n) atTop (𝓝 0) := by
    have hA := hScale.const_mul (2 * (44 : ℝ) ^ 2)
    have hB := hEnergy.const_mul (6 * (24 : ℝ) ^ 2)
    rw [mul_zero] at hA hB
    refine squeeze_zero (fun n ↦ by positivity [hW n]) (fun n ↦ ?_)
      (by simpa only [add_zero] using hA.add hB)
    let a := (44 : ℝ)
    let b := 24 * Real.sqrt (3 * W n) * ‖z n‖
    have hP : L n ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
      change (a + b) ^ 2 ≤ _
      nlinarith only [sq_nonneg (a - b)]
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (k n + 1))) (hW n).le
    refine h.trans_eq ?_
    unfold a b
    rw [mul_pow ((24 : ℝ) * _) _ 2, mul_pow (24 : ℝ) _ 2,
      Real.sq_sqrt (by positivity : 0 ≤ 3 * W n)]
    change _ = 2 * (44 : ℝ) ^ 2 * (((k n + 1 : ℕ) : ℝ) / W n) +
      6 * (24 : ℝ) ^ 2 * (((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2)
    field_simp [(hW n).ne']
    ring
  have hH (n : ℕ) : Measurable (H n) :=
    Real.measurable_log.comp (ENNReal.measurable_toReal.comp (measurable_ringJacobianPrefactor _ _ _))
  have hLip (n : ℕ) := log_ringJacobianPrefactor_sub_le_of_sqrtEnergy (m n) (k n)
    (by have := hk n; omega) (z n) (hz n)
  have hGibbs (n : ℕ) := ringProfileWeight_eq_gibbsWeight_jacobian (m n) (k n)
    (by have := hk n; omega) (z n) (hz n)
  have hFin (n : ℕ) : (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞ := by
    unfold W H q
    simpa only [← hGibbs n] using ringProfileWeight_lintegral_ne_top (m n) (k n) (hk n) (z n)
  have hTV := tendsto_tvDist_pinnedRingGibbsProbabilityLaw_of_sublinearWidth_varyingEnergyAndSlope
    q hq (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hqBulk k
    (fun n ↦ by have := hk n; omega) W L hW hL hWidth H hH hLip hFin hScale hSlope
  have hP : Tendsto (fun n ↦ tvDist
      (pointwisePinnedIncrementProbabilityLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n + 1)))
      (quadraticRingGaussianIncrementLaw (q n) (W n) (k n) : Measure (RingIncrements (k n + 1)))) atTop (𝓝 0) := by
    refine hTV.congr fun n ↦ ?_
    rw [pointwisePinnedIncrementProbabilityLaw_eq_gibbs_of_weight_at_energy _ _ (hk n) _ (hz n) (q n)
      (hH n) (hGibbs n) (hFin n)]
  have hQ := tendsto_tvDist_quadraticRingGaussianIncrementLaw_zero_of_length_mul_energy k q W hq hW hEnergy
  exact squeeze_zero (fun _ ↦ tvDist_nonneg) (fun _ ↦ tvDist_triangle _ _ _)
    (by simpa only [add_zero] using hP.add hQ)

theorem tendsto_rightEigenlineInterpolatedLogMassPathLaw_of_length_mul_energy_sublinearWidth
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one)) := by
  apply tendsto_ringIncrementPathReadout_of_totalVariation le_rfl zero_lt_one k hK
    (fun n ↦ ((m n + 2 : ℕ) : ℝ)) (fun n ↦ by positivity)
  simpa only [rightEigenlineIncrementLaw_eq_profile _ _ (hk _) _ (hz _)] using
    tendsto_pointwisePinnedIncrement_tvDist_quadratic_zero_of_length_mul_energy_sublinearWidth m k z hk hz hWidth hScale hEnergy

theorem tendsto_leftEigenlineInterpolatedLogMassPathLaw_of_length_mul_energy_sublinearWidth
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one)) := by
  have hnorm (n : ℕ) : ‖Complex.conjCLE (z n)‖ = ‖z n‖ := Complex.norm_conj _
  simpa only [leftEigenlineIncrementLaw_eq_right_conj] using
    tendsto_rightEigenlineInterpolatedLogMassPathLaw_of_length_mul_energy_sublinearWidth m k (fun n ↦ Complex.conjCLE (z n))
      hk hK (fun n ↦ by rw [hnorm]; exact hz n) hWidth hScale (by simpa only [hnorm] using hEnergy)

theorem eventually_uniform_pointwisePinnedIncrement_tvDist_of_length_mul_radius_sublinearWidth
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hR : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * (r n) ^ 2) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ r n →
      tvDist (pointwisePinnedIncrementProbabilityLaw (m n) (k n) (hk n) z : Measure (RingIncrements (k n + 1)))
        (quadraticRingGaussianIncrementLaw 0 (m n + 2 : ℕ) (k n) : Measure (RingIncrements (k n + 1))) < ε := by
  let S (n : ℕ) := {z : ℂ | ‖z‖ ≤ r n}
  have hS (n : ℕ) : (S n).Nonempty := ⟨0, by simpa only [S, mem_ofPred_eq, norm_zero] using hr n⟩
  exact eventually_forall_mem_of_tendsto_along_selections S hS
    (fun n z ↦ tvDist
      (pointwisePinnedIncrementProbabilityLaw (m n) (k n) (hk n) z : Measure (RingIncrements (k n + 1)))
      (quadraticRingGaussianIncrementLaw 0 (m n + 2 : ℕ) (k n) : Measure (RingIncrements (k n + 1))))
    0 (fun z hz ↦ tendsto_pointwisePinnedIncrement_tvDist_quadratic_zero_of_length_mul_energy_sublinearWidth m k z hk
      (fun n ↦ (show ‖z n‖ ≤ r n from hz n).trans (hr' n)) hWidth hScale
      (tendsto_length_mul_norm_sq_of_disk hz hR)) (Iio ε) (Iio_mem_nhds hε)

theorem eventually_uniform_eigenline_pathLaws_of_length_mul_radius_sublinearWidth
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hR : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * (r n) ^ 2) atTop (𝓝 0))
    {U V : Set (ProbabilityMeasure C(unitInterval, ℝ))}
    (hU : U ∈ 𝓝 (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one))
    (hV : V ∈ 𝓝 (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one)) :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ r n →
      let T := ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))
      (rightEigenlineIncrementLaw (m n) (k n) (hk n) z).map T ∈ U ∧
      (leftEigenlineIncrementLaw (m n) (k n) (hk n) z).map T ∈ V := by
  let S (n : ℕ) := {z : ℂ | ‖z‖ ≤ r n}
  have hS (n : ℕ) : (S n).Nonempty := ⟨0, by simpa only [S, mem_ofPred_eq, norm_zero] using hr n⟩
  let T (n : ℕ) := ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))
  let P (n : ℕ) (z : ℂ) :=
    ((rightEigenlineIncrementLaw (m n) (k n) (hk n) z).map (T n),
      (leftEigenlineIncrementLaw (m n) (k n) (hk n) z).map (T n))
  let p := quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one
  have h (z : ℕ → ℂ) (hz : ∀ n, z n ∈ S n) :
      Tendsto (fun n ↦ P n (z n)) atTop (𝓝 (p, p)) := by
    have hZ (n : ℕ) : ‖z n‖ ≤ 1 := (show ‖z n‖ ≤ r n from hz n).trans (hr' n)
    have hE := tendsto_length_mul_norm_sq_of_disk hz hR
    exact (tendsto_rightEigenlineInterpolatedLogMassPathLaw_of_length_mul_energy_sublinearWidth m k z hk hK hZ hWidth hScale hE).prodMk_nhds
      (tendsto_leftEigenlineInterpolatedLogMassPathLaw_of_length_mul_energy_sublinearWidth m k z hk hK hZ hWidth hScale hE)
  exact eventually_forall_mem_of_tendsto_along_selections S hS P (p, p) h (U ×ˢ V) (prod_mem_nhds hU hV)

open PlanarPoissonSample

section

variable (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
variable (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
variable (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
variable (hEnergy : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2) atTop (𝓝 0))

include hK hz hWidth hScale hEnergy

theorem tendsto_lengthEnergyLogMassRangeLaw_of_sublinearWidth :
    Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (fun y ↦ Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)) * ringLogMassRange y))
      atTop (𝓝 (quadraticRingBridgeRangeLaw 0 le_rfl zero_lt_one)) :=
  tendsto_ringLogMassRangeLaw_of_path (fun n ↦ Nat.zero_lt_succ (k n)) (fun _ ↦ Real.sqrt_nonneg _)
    (tendsto_rightEigenlineInterpolatedLogMassPathLaw_of_length_mul_energy_sublinearWidth m k z hk hK hz hWidth hScale hEnergy)

theorem tendsto_lengthEnergyLogMassRangeTail_of_sublinearWidth (x : ℝ) :
    Tendsto (fun n ↦ ((rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (fun y ↦ Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)) * ringLogMassRange y) :
        Measure ℝ).real (Ioi x))
      atTop (𝓝 (poissonSwitchBridgeKuiperTail (x / quadraticRingBridgeScale 0))) :=
  tendsto_measureReal_quadraticRingBridgeRangeLaw_tail le_rfl zero_lt_one
    (tendsto_lengthEnergyLogMassRangeLaw_of_sublinearWidth m k z hk hK hz hWidth hScale hEnergy) x

theorem tendsto_lengthEnergyBlockMassFluctuationLaw_of_sublinearWidth :
    Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringBlockMassFluctuationReadout (k n + 1)
        (Real.sqrt (((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ))) ∘
        ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))))
      atTop (𝓝 (quadraticRingCenteredBridgeLaw 0 le_rfl zero_lt_one)) := by
  let W (n : ℕ) : ℝ := (m n + 2 : ℕ)
  have hWp (n : ℕ) : 0 < W n := by unfold W; positivity
  have hSmall : Tendsto (fun n ↦ Real.sqrt (((k n + 1 : ℕ) : ℝ) / W n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hScale
  exact tendsto_ringBlockMassFluctuationLaw_of_path (fun n ↦ Nat.zero_lt_succ (k n))
    (fun n ↦ Real.sqrt_pos.mpr (div_pos (by positivity) (hWp n))) hSmall
    (tendsto_rightEigenlineInterpolatedLogMassPathLaw_of_length_mul_energy_sublinearWidth m k z hk hK hz hWidth hScale hEnergy)

theorem tendsto_lengthEnergyScaledBlockMass_of_sublinearWidth (j : ∀ n, Fin (k n + 1)) :
    Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (fun y ↦ Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)) *
        (((k n + 1 : ℕ) : ℝ) * normalizedProfileBlockMass ((pinnedIncrementEquiv (k n)).symm y) (j n) - 1)))
      atTop (𝓝 (⟨gaussianReal 0 (1 / 8 : ℝ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  simpa only [sub_zero, mul_one] using tendsto_scaledBlockMass_of_fluctuationLaw
    (q := 0) le_rfl zero_lt_one k (fun n ↦ ((m n + 2 : ℕ) : ℝ)) (fun n ↦ by positivity) _
    (tendsto_lengthEnergyBlockMassFluctuationLaw_of_sublinearWidth m k z hk hK hz hWidth hScale hEnergy) j

end

end NHBandPoisson
