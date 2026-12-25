module

public import NHBandPoisson.CriticalRingMassStatistics
public import NHBandPoisson.BlockEntropySecondOrder

/-! The participation and entropy statistics have quadratic readouts
on fluctuation paths. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

def ringBlockMassSecondOrderReadout (ℓ : ℕ) (s : ℝ) (f : C(unitInterval, ℝ)) : ℝ × ℝ :=
  (ringPathSiteMean ℓ (f ^ 2),
    ringPathSiteMean ℓ (massEntropyDensityPath (1 + s • f) - s • f) / s ^ 2)

def unitIntervalMassSecondOrderReadout (f : C(unitInterval, ℝ)) : ℝ × ℝ :=
  (unitIntervalPathMean (f ^ 2), unitIntervalPathMean (f ^ 2) / 2)

theorem continuous_ringBlockMassSecondOrderReadout (ℓ : ℕ) (s : ℝ) :
    Continuous (ringBlockMassSecondOrderReadout ℓ s) := by
  have hE : Continuous (fun f : C(unitInterval, ℝ) ↦ massEntropyDensityPath (1 + s • f)) :=
    (⟨fun x : ℝ ↦ x * Real.log x, Real.continuous_mul_log⟩ : C(ℝ, ℝ)).continuous_postcomp.comp
      (continuous_const.add (continuous_id.const_smul s))
  exact ((ringPathSiteMean ℓ).continuous.comp (continuous_id.pow 2)).prodMk
    (((ringPathSiteMean ℓ).continuous.comp (hE.sub (continuous_id.const_smul s))).div_const _)

theorem continuous_unitIntervalMassSecondOrderReadout :
    Continuous unitIntervalMassSecondOrderReadout :=
  (unitIntervalPathMean.continuous.comp (continuous_id.pow 2)).prodMk
    ((unitIntervalPathMean.continuous.comp (continuous_id.pow 2)).div_const _)

theorem abs_ringBlockMassSecondOrderReadout_entropy_sub_le {ℓ : ℕ}
    (hℓ : 0 < ℓ) {s : ℝ} (hs : 0 < s) (f : C(unitInterval, ℝ)) (hSmall : s * ‖f‖ ≤ 1 / 2) :
    |(ringBlockMassSecondOrderReadout ℓ s f).2 - (ringBlockMassSecondOrderReadout ℓ s f).1 / 2| ≤
      4 * s * ‖f‖ ^ 3 := by
  let E := massEntropyDensityPath (1 + s • f) - s • f - (s ^ 2 / 2) • f ^ 2
  have hBound (t : unitInterval) : |E t| ≤ 4 * (s * ‖f‖) ^ 3 := by
    have hA : |s * f t| ≤ s * ‖f‖ := by
      rw [abs_mul, abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm t) hs.le
    have h := abs_mulLog_one_add_sub_quadratic_le (hA.trans hSmall)
    have he : E t = (1 + s * f t) * Real.log (1 + s * f t) - s * f t - (s * f t) ^ 2 / 2 := by
      simp only [E, massEntropyDensityPath, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
        ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.pow_apply]
      ring
    rw [he]
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hA 3) (by norm_num))
  have hMean := abs_ringPathSiteMean_le hℓ E hBound
  have hEq : (ringBlockMassSecondOrderReadout ℓ s f).2 - (ringBlockMassSecondOrderReadout ℓ s f).1 / 2 =
      ringPathSiteMean ℓ E / s ^ 2 := by
    simp only [ringBlockMassSecondOrderReadout, E, map_sub, map_smul, smul_eq_mul]
    field_simp [hs.ne']
  rw [hEq, abs_div, abs_of_nonneg (sq_nonneg s)]
  refine (div_le_div_of_nonneg_right hMean (sq_nonneg s)).trans_eq ?_
  field_simp [hs.ne']

theorem tendsto_ringBlockMassSecondOrderReadout
    (ℓ : ℕ → ℕ) (hℓ : ∀ n, 0 < ℓ n) (hLen : Tendsto ℓ atTop atTop)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hS : Tendsto s atTop (𝓝 0))
    {f : ℕ → C(unitInterval, ℝ)} {g : C(unitInterval, ℝ)} (hF : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n ↦ ringBlockMassSecondOrderReadout (ℓ n) (s n) (f n)) atTop
      (𝓝 (unitIntervalMassSecondOrderReadout g)) := by
  have h₁ := tendsto_ringPathSiteMean_of_tendsto ℓ hℓ hLen (hF.pow 2)
  have hSmall : Tendsto (fun n ↦ s n * ‖f n‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using hS.mul hF.norm
  have hError : Tendsto (fun n ↦ 4 * s n * ‖f n‖ ^ 3) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using (hS.const_mul 4).mul (hF.norm.pow 3)
  have hDiff : Tendsto (fun n ↦ dist (ringPathSiteMean (ℓ n) (f n ^ 2) / 2)
      (ringBlockMassSecondOrderReadout (ℓ n) (s n) (f n)).2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hError
    filter_upwards [hSmall.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    rw [dist_comm, Real.dist_eq]
    exact abs_ringBlockMassSecondOrderReadout_entropy_sub_le (hℓ n) (hs n) (f n) hn.le
  exact h₁.prodMk_nhds ((h₁.div_const 2).congr_dist hDiff)

end NHBandPoisson

