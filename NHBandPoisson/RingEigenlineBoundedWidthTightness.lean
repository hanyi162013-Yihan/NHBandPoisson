module

public import NHBandPoisson.PinnedRingGibbsPathQuadraticTests
public import NHBandPoisson.LengthEnergyEigenlineBridge
public import NHBandPoisson.CyclicGaussianBridgeVaryingEnergy

/-! Scaled log-mass profiles of the actual pointwise ring eigenlines
remain tight when both length-to-width and length times energy stay bounded. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem exists_comparisons_rightEigenlineInterpolatedLogMassPathLaw_of_boundedWidthAndEnergy
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ) ≤ A)
    (hEnergy : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ B) :
    let Q (n : ℕ) := quadraticRingInterpolatedPathLaw (min (‖z n‖ ^ 2) (1 - 1 / 2))
      ((m n + 2 : ℕ) : ℝ) (k n + 1)
    Tendsto Q atTop (𝓝 (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one)) ∧
      (∃ C > (0 : ℝ), ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ (U : Set C(unitInterval, ℝ)), MeasurableSet U →
          let P := (((rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
            (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ))))) :
              Measure C(unitInterval, ℝ))
          let R := (Q n : Measure C(unitInterval, ℝ))
          P.real U ≤ d n + C * Real.sqrt (R.real U) ∧ R.real U ≤ d n + C * Real.sqrt (P.real U)) ∧
      ∃ C > (0 : ℝ), ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,
          let P := (((rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
            (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ))))) :
              Measure C(unitInterval, ℝ))
          let R := (Q n : Measure C(unitInterval, ℝ))
          ∀ ψ : C(unitInterval, ℝ) → ℝ, Measurable ψ → ∀ B : ℝ, 0 ≤ B → (∀ x, |ψ x| ≤ B) →
            |∫ x, ψ x ∂P| ≤ 2 * B * d n + C * Real.sqrt (∫ x, ψ x ^ 2 ∂R) ∧
            |∫ x, ψ x ∂R| ≤ C * Real.sqrt ((∫ x, ψ x ^ 2 ∂P) + 2 * B ^ 2 * d n) := by
  let W (n : ℕ) : ℝ := (m n + 2 : ℕ)
  let q (n : ℕ) := ‖z n‖ ^ 2
  let L (n : ℕ) := 44 + 24 * Real.sqrt (3 * W n) * ‖z n‖
  let H (n : ℕ) (y : RingIncrements (k n + 1)) := Real.log (ringJacobianPrefactor (m n) (k n) (z n) y).toReal
  have hW (n : ℕ) : 0 < W n := by unfold W; positivity
  have hq (n : ℕ) : 0 ≤ q n := sq_nonneg _
  have hL (n : ℕ) : 0 ≤ L n := by unfold L; positivity
  have hM (n : ℕ) : 0 < ((k n + 1 : ℕ) : ℝ) := by positivity
  have hKL : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK)
  have hqLim : Tendsto q atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hKL).const_mul B
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall hq) ?_ h
    filter_upwards [hEnergy] with n hn
    have h : q n ≤ B / ((k n + 1 : ℕ) : ℝ) :=
      (le_div_iff₀ (hM n)).mpr (by rw [mul_comm]; exact hn)
    simpa only [Function.comp_apply, div_eq_mul_inv] using h
  have hqBulk : ∀ᶠ n in atTop, q n ≤ 1 - (1 / 2 : ℝ) :=
    (hqLim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 - 1 / 2))).mono (fun _ hn ↦ hn.le)
  let D := 2 * (44 : ℝ) ^ 2 * A + 6 * (24 : ℝ) ^ 2 * B
  have hD : 0 ≤ D := by unfold D; positivity
  have hSlope : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * L n ^ 2 / W n ≤ D := by
    filter_upwards [hScale, hEnergy] with n hAₙ hBₙ
    let M : ℝ := (k n + 1 : ℕ)
    let a := (44 : ℝ)
    let b := 24 * Real.sqrt (3 * W n) * ‖z n‖
    have hP : L n ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
      change (a + b) ^ 2 ≤ _
      nlinarith only [sq_nonneg (a - b)]
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP (hM n).le) (hW n).le
    refine h.trans ?_
    have he : M * (2 * (a ^ 2 + b ^ 2)) / W n =
        2 * (44 : ℝ) ^ 2 * (M / W n) + 6 * (24 : ℝ) ^ 2 * (M * ‖z n‖ ^ 2) := by
      unfold a b
      rw [mul_pow ((24 : ℝ) * _) _ 2, mul_pow (24 : ℝ) _ 2, Real.sq_sqrt (by positivity : 0 ≤ 3 * W n)]
      field_simp [(hW n).ne']
      ring
    rw [he]
    exact add_le_add (mul_le_mul_of_nonneg_left hAₙ (by norm_num)) (mul_le_mul_of_nonneg_left hBₙ (by norm_num))
  have hH (n : ℕ) : Measurable (H n) :=
    Real.measurable_log.comp (ENNReal.measurable_toReal.comp (measurable_ringJacobianPrefactor _ _ _))
  have hLip (n : ℕ) := log_ringJacobianPrefactor_sub_le_of_sqrtEnergy (m n) (k n)
    (by have := hk n; omega) (z n) (hz n)
  have hGibbs (n : ℕ) := ringProfileWeight_eq_gibbsWeight_jacobian (m n) (k n)
    (by have := hk n; omega) (z n) (hz n)
  have hFin (n : ℕ) : (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞ := by
    unfold W H q
    simpa only [← hGibbs n] using ringProfileWeight_lintegral_ne_top (m n) (k n) (hk n) (z n)
  have hLaw (n : ℕ) : rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) =
      pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n) := by
    rw [rightEigenlineIncrementLaw_eq_profile _ _ (hk n) _ (hz n),
      pointwisePinnedIncrementProbabilityLaw_eq_gibbs_of_weight_at_energy _ _ (hk n) _ (hz n) (q n)
        (hH n) (hGibbs n) (hFin n)]
  refine ⟨?_, ?_, ?_⟩
  · have hMin : Tendsto (fun n ↦ min (q n) (1 - 1 / 2)) atTop (𝓝 (0 : ℝ)) := by
      have h := hqLim.min (tendsto_const_nhds (x := (1 - 1 / 2 : ℝ)))
      norm_num at h ⊢
      exact h
    exact tendsto_quadraticRingInterpolatedPathLaw_bridge_of_varyingEnergy _ le_rfl zero_lt_one
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (fun n ↦ le_min (hq n) (by norm_num)) (fun n ↦ min_le_right _ _) hMin k hK W hW
  · simp_rw [hLaw]
    exact exists_eventually_measureReal_pinnedRingGibbsInterpolatedPathLaw_comp_of_boundedWidth q hq
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hqBulk k (fun n ↦ by have := hk n; omega)
      W L hW hL hWidth H hH hLip hFin hD hScale hSlope
  · simp_rw [hLaw]
    exact exists_eventually_integral_pinnedRingGibbsInterpolatedPathLaw_comp_of_boundedWidth q hq
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hqBulk k (fun n ↦ by have := hk n; omega)
      W L hW hL hWidth H hH hLip hFin hD hScale hSlope

theorem exists_comparison_rightEigenlineInterpolatedLogMassPathLaw_of_boundedWidthAndEnergy
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ) ≤ A)
    (hEnergy : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ B) :
    let Q (n : ℕ) := quadraticRingInterpolatedPathLaw (min (‖z n‖ ^ 2) (1 - 1 / 2))
      ((m n + 2 : ℕ) : ℝ) (k n + 1)
    Tendsto Q atTop (𝓝 (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one)) ∧
      ∃ C > (0 : ℝ), ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ (U : Set C(unitInterval, ℝ)), MeasurableSet U →
          let P := (((rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
            (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ))))) :
              Measure C(unitInterval, ℝ))
          let R := (Q n : Measure C(unitInterval, ℝ))
          P.real U ≤ d n + C * Real.sqrt (R.real U) ∧ R.real U ≤ d n + C * Real.sqrt (P.real U) := by
  obtain ⟨hQ, hEvent, _⟩ := exists_comparisons_rightEigenlineInterpolatedLogMassPathLaw_of_boundedWidthAndEnergy
    m k z hk hK hz hWidth hA hB hScale hEnergy
  exact ⟨hQ, hEvent⟩

theorem exists_bound_rightEigenlineInterpolatedLogMassPathLaw_of_boundedWidthAndEnergy
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ) ≤ A)
    (hEnergy : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ B) :
    let Q (n : ℕ) := quadraticRingInterpolatedPathLaw (min (‖z n‖ ^ 2) (1 - 1 / 2))
      ((m n + 2 : ℕ) : ℝ) (k n + 1)
    Tendsto Q atTop (𝓝 (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one)) ∧
      ∃ C > (0 : ℝ), ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ (U : Set C(unitInterval, ℝ)), MeasurableSet U →
          (((rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
            (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ))))) :
              Measure C(unitInterval, ℝ)).real U ≤ d n + C * Real.sqrt ((Q n : Measure _).real U) := by
  obtain ⟨hQ, C, hC, d, hd, h⟩ := exists_comparison_rightEigenlineInterpolatedLogMassPathLaw_of_boundedWidthAndEnergy
    m k z hk hK hz hWidth hA hB hScale hEnergy
  exact ⟨hQ, C, hC, d, hd, h.mono fun _ hn U hU ↦ (hn U hU).1⟩

theorem isTightMeasureSet_rightEigenlineInterpolatedLogMassPathLaw_of_boundedWidthAndEnergy
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ) ≤ A)
    (hEnergy : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ B) :
    IsTightMeasureSet (range fun n ↦ ((rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))) :
        Measure C(unitInterval, ℝ))) := by
  obtain ⟨_, C, hC, d, hd, hEvent⟩ := exists_bound_rightEigenlineInterpolatedLogMassPathLaw_of_boundedWidthAndEnergy
    m k z hk hK hz hWidth hA hB hScale hEnergy
  let Q (n : ℕ) := quadraticRingInterpolatedPathLaw (min (‖z n‖ ^ 2) (1 - 1 / 2))
    ((m n + 2 : ℕ) : ℝ) (k n + 1)
  have hTight : IsTightMeasureSet (range fun n ↦ (Q n : Measure C(unitInterval, ℝ))) :=
    isTightMeasureSet_quadraticRingInterpolatedPathLaw_varyingEnergy _ (fun _ ↦ le_min (sq_nonneg _) (by norm_num))
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (fun _ ↦ min_le_right _ _)
      (fun n ↦ k n + 1) (fun _ ↦ Nat.succ_pos _) _ (fun _ ↦ by positivity)
  exact isTightMeasureSet_range_of_eventually_measureReal_le_sqrt _ Q hTight hC d hd hEvent

theorem isTightMeasureSet_leftEigenlineInterpolatedLogMassPathLaw_of_boundedWidthAndEnergy
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ) ≤ A)
    (hEnergy : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ B) :
    IsTightMeasureSet (range fun n ↦ ((leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))) :
        Measure C(unitInterval, ℝ))) := by
  have hNorm (n : ℕ) : ‖Complex.conjCLE (z n)‖ = ‖z n‖ := Complex.norm_conj _
  simpa only [leftEigenlineIncrementLaw_eq_right_conj] using
    isTightMeasureSet_rightEigenlineInterpolatedLogMassPathLaw_of_boundedWidthAndEnergy
      m k (fun n ↦ Complex.conjCLE (z n)) hk hK (fun n ↦ by rw [hNorm]; exact hz n)
      hWidth hA hB hScale (by simpa only [hNorm] using hEnergy)

end NHBandPoisson
