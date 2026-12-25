module

public import NHBandPoisson.CriticalRingEnergyLinearReadout
public import NHBandPoisson.TightProbabilityCharacteristicComparison
public import NHBandPoisson.PinnedRingGibbsBoundedWidthTightness
public import NHBandPoisson.CyclicGaussianBridgeVaryingEnergy

/-! At bounded length-to-width ratio, the clipped nonlinear energy
tilt preserves the Brownian-bridge path limit of the Gaussian ring. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

def ringIncrementPathReadoutCLM (ℓ : ℕ) (c : ℝ) : RingIncrements ℓ →L[ℝ] C(unitInterval, ℝ) :=
  (quadraticRingInterpolatedPath ℓ c).comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ℓ ↦ ℝ)).symm.toContinuousLinearMap.comp
      (incrementHyperplane ℓ).subtypeL)

theorem ringIncrementPathReadoutCLM_apply (ℓ : ℕ) (c : ℝ) (y : RingIncrements ℓ) :
    ringIncrementPathReadoutCLM ℓ c y = ringIncrementPathReadout ℓ c y := rfl

def ringClippedEnergyTiltProbabilityLaw (k : ℕ) {q W T : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hW : 0 < W) (hT : 0 < T) (hTS : 2 * T ≤ Real.sqrt W) :
    ProbabilityMeasure (RingIncrements (k + 1)) :=
  ⟨(quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k + 1))).tilted
      (ringClippedEnergyOnIncrements q W T),
    by
      obtain ⟨M, hM⟩ := exists_abs_ringSmoothClippedEnergyLogRatio_le hq hq' hW hT hTS (k + 1)
      exact isProbabilityMeasure_tilted (integrable_exp_of_measurable_abs_le
        (measurable_ringClippedEnergyOnIncrements (k + 1) q W T)
        (M := M) (fun x ↦ hM (WithLp.toLp 2 (fun i ↦ Real.sqrt W * x.val i))))⟩

set_option maxHeartbeats 3900000 in
theorem tendsto_ringClippedEnergyTiltInterpolatedPathLaw_of_boundedWidth
    (q : ℕ → ℝ) {q₀ δ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (k : ℕ → ℕ) (hK : Tendsto k atTop atTop) (W T : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hT : ∀ n, 0 < T n)
    (hTS : ∀ n, 2 * T n ≤ Real.sqrt (W n))
    {A : ℝ} (hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / W n ≤ A)
    (hRadius : Tendsto (fun n ↦ T n / Real.sqrt (W n)) atTop (𝓝 0))
    (hSmall : Tendsto (fun n ↦ T n ^ 3 / W n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (ringClippedEnergyTiltProbabilityLaw (k n) (hq n)
      ((hBulk n).trans (sub_le_self 1 hδ.le)) (hW n) (hT n) (hTS n)).map
        (ringIncrementPathReadout (k n + 1) (Real.sqrt (W n / ((k n + 1 : ℕ) : ℝ))))) atTop
      (𝓝 (quadraticRingBrownianBridgePathLaw q₀ hq₀ hq₀')) := by
  let ℓ (n : ℕ) := k n + 1
  let QI (n : ℕ) := quadraticRingGaussianIncrementLaw (q n) (W n) (k n)
  let F (n : ℕ) := ringClippedEnergyOnIncrements (ℓ := ℓ n) (q n) (W n) (T n)
  have hq' (n : ℕ) : q n ≤ 1 := (hBulk n).trans (sub_le_self 1 hδ.le)
  let PI (n : ℕ) := ringClippedEnergyTiltProbabilityLaw (k n) (hq n) (hq' n) (hW n) (hT n) (hTS n)
  let Path (n : ℕ) := ringIncrementPathReadoutCLM (ℓ n) (Real.sqrt (W n / (ℓ n : ℝ)))
  let P (n : ℕ) := (PI n).map (Path n)
  let Q (n : ℕ) := (QI n).map (Path n)
  have hQE (n : ℕ) : Q n = quadraticRingInterpolatedPathLaw (q n) (W n) (ℓ n) :=
    quadraticRingGaussianIncrementLaw_map_path _ _ _
  have hQ : Tendsto Q atTop (𝓝 (quadraticRingBrownianBridgePathLaw q₀ hq₀ hq₀')) := by
    rw [show Q = _ from funext hQE]
    exact tendsto_quadraticRingInterpolatedPathLaw_bridge_of_varyingEnergy q hq₀ hq₀' hδ hδ'
      hq hBulk hQL k hK W hW
  have hQT : IsTightMeasureSet (range fun n ↦ (Q n : Measure C(unitInterval, ℝ))) := by
    simp_rw [hQE]
    exact isTightMeasureSet_quadraticRingInterpolatedPathLaw_varyingEnergy q hq hδ hδ' hBulk ℓ
      (fun n ↦ Nat.succ_pos _) W hW
  obtain ⟨D, hD, hMom⟩ := exists_integral_exp_centered_ringClippedEnergyOnIncrements_le_of_bulk hδ hδ'
  have hRate (a : ℝ) : ∀ᶠ n in atTop, 4 * a * T n ^ 3 / W n ≤ 1 := by
    have h := hSmall.const_mul (4 * a)
    rw [mul_zero] at h
    filter_upwards [h.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    exact (le_of_lt (by rw [mul_div_assoc]; exact hn))
  have hPT : IsTightMeasureSet (range fun n ↦ (P n : Measure C(unitInterval, ℝ))) := by
    let J := Real.exp (4 * D * A)
    refine isTightMeasureSet_range_of_eventually_measureReal_le_sqrt P Q hQT
      (show 0 < Real.sqrt J from Real.sqrt_pos.mpr (Real.exp_pos _)) (fun _ ↦ 0) tendsto_const_nhds ?_
    filter_upwards [hRate D, hScale] with n hRateₙ hA
    intro U hU
    have hPM : Measurable (Path n) := (Path n).continuous.measurable
    unfold P Q
    rw [measureReal_def, ProbabilityMeasure.toMeasure_map, Measure.map_apply hPM hU]
    simp only [zero_add]
    have hQe : (((QI n).map (Path n)) : Measure C(unitInterval, ℝ)).real U =
        (QI n : Measure (RingIncrements (ℓ n))).real ((Path n) ⁻¹' U) := by
      rw [measureReal_def, ProbabilityMeasure.toMeasure_map, Measure.map_apply hPM hU]
      rfl
    rw [hQe]
    have hM := hMom (hq n) (hBulk n) (k n) (hW n) (hT n) (hTS n) (2 : ℝ)
      (show D * 2 ^ 2 * T n ^ 3 / W n ≤ 1 from (by convert hRateₙ using 1; ring))
    have hMm : Real.exp (D * 2 ^ 2 * ((ℓ n : ℝ) / W n)) ≤ J := by
      unfold J
      exact Real.exp_le_exp.mpr (by rw [show D * 2 ^ 2 = 4 * D by ring]; gcongr)
    obtain ⟨M, hB⟩ := exists_abs_ringSmoothClippedEnergyLogRatio_le (hq n) (hq' n) (hW n) (hT n) (hTS n) (ℓ n)
    exact measureReal_tilted_le_sqrt_of_centered_exp_secondMoment (QI n : Measure (RingIncrements (ℓ n)))
      (measurable_ringClippedEnergyOnIncrements (ℓ n) (q n) (W n) (T n))
      (M := M) (fun x ↦ hB (WithLp.toLp 2 (fun i ↦ Real.sqrt (W n) * x.val i))) (hM.trans hMm) (hPM hU)
  obtain ⟨C, hC, D', hD', hRead⟩ := exists_norm_integral_dual_ringClippedEnergyTilt_sub_le_of_bulk hδ hδ'
  have hChar (L : C(unitInterval, ℝ) →L[ℝ] ℝ) :
      Tendsto (fun n ↦ ‖charFunDual (P n : Measure _) L - charFunDual (Q n : Measure _) L‖) atTop (𝓝 0) := by
    let r (n : ℕ) := T n / Real.sqrt (W n)
    let a (n : ℕ) := Real.log ((Real.sqrt (r n))⁻¹)
    let J := Real.exp (4 * D' * A)
    have hε : Tendsto (fun n ↦ 2 * (J + C) * Real.sqrt (r n)) atTop (𝓝 0) := by
      have h := ((Real.continuous_sqrt.tendsto 0).comp hRadius).const_mul (2 * (J + C))
      simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero] using h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) ?_ hε
    filter_upwards [hRate D', hScale] with n hRateₙ hA
    let ψ (x : ℝ) := Complex.exp ((x : ℂ) * Complex.I)
    have hψ : Measurable ψ := Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable).mul_const _)
    have hψB (x : ℝ) : ‖ψ x‖ ≤ 1 := by simp [ψ, Complex.norm_exp, Complex.mul_re]
    have h := hRead (hq n) (hBulk n) (hW n) (hT n) (hTS n) hRateₙ (k n) (a n)
      (L.comp (Path n)) ψ hψ hψB
    have hr : 0 < r n := div_pos (hT n) (Real.sqrt_pos.mpr (hW n))
    have hs : 0 < Real.sqrt (r n) := Real.sqrt_pos.mpr hr
    have ha : Real.exp (a n) = (Real.sqrt (r n))⁻¹ := Real.exp_log (inv_pos.mpr hs)
    have hJₙ : Real.exp (4 * D' * ((ℓ n : ℝ) / W n)) ≤ J :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hA (by positivity))
    unfold P Q
    simp only [ProbabilityMeasure.toMeasure_map, charFunDual_map]
    simp only [charFunDual_apply]
    refine h.trans ?_
    rw [ha, div_inv_eq_mul]
    have hr₁ : (Real.sqrt (r n))⁻¹ * (C * T n / Real.sqrt (W n)) = C * Real.sqrt (r n) := by
      rw [mul_div_assoc]
      change (Real.sqrt (r n))⁻¹ * (C * r n) = _
      calc
        _ = (Real.sqrt (r n))⁻¹ * (C * (Real.sqrt (r n)) ^ 2) := by rw [Real.sq_sqrt hr.le]
        _ = _ := by field_simp [hs.ne']
    rw [hr₁]
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hJₙ hs.le) le_rfl) (by norm_num)).trans_eq ?_
    ring
  exact tendsto_probabilityMeasure_of_isTight_of_charFunDual_sub_tendsto_zero hPT hQ hChar

end NHBandPoisson
