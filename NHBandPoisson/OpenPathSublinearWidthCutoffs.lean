module

public import NHBandPoisson.OpenPathLogSquaredWidthCutoffs

/-! The exterior cutoff may grow with the path length while remaining
small on the square-root-width scale. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

def openPathSublinearOuterCutoff (M W : ℝ) : ℝ :=
  max (openPathLogCubeCutoff W)
    (min (Real.sqrt W) (Real.sqrt M + Real.sqrt (Real.sqrt W)))

theorem openPathLogCubeCutoff_le_sublinearOuterCutoff (M W : ℝ) :
    openPathLogCubeCutoff W ≤ openPathSublinearOuterCutoff M W := le_max_left _ _

theorem openPathSublinearOuterCutoff_le_sqrt (M W : ℝ) :
    openPathSublinearOuterCutoff M W ≤ Real.sqrt W :=
  max_le (openPathLogCubeCutoff_le_sqrt W) (min_le_left _ _)

theorem sublinearWidth_cutoff_rates
    (M W : ℕ → ℝ) (hM : ∀ n, 0 ≤ M n) (hW : ∀ n, 1 ≤ W n) (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ M n / W n) atTop (𝓝 0)) :
    let s (n : ℕ) := Real.sqrt (W n)
    let T (n : ℕ) := openPathLogCubeCutoff (W n)
    let V (n : ℕ) := openPathSublinearOuterCutoff (M n) (W n)
    Tendsto (fun n ↦ V n / s n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ M n / (s n * V n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ M n * T n ^ 3 / (s n * V n ^ 2)) atTop (𝓝 0) ∧
      ∀ j : ℕ, ∀ b > (0 : ℝ), Tendsto (fun n ↦ W n ^ j * Real.exp (-(b * V n ^ 2))) atTop (𝓝 0) := by
  intro s T V
  let U (n : ℕ) := Real.sqrt (M n) + Real.sqrt (s n)
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hWp n)
  have hs₂ (n : ℕ) : s n ^ 2 = W n := Real.sq_sqrt (hWp n).le
  have hV (n : ℕ) : 1 ≤ V n := (one_le_openPathLogCubeCutoff (hW n)).trans (le_max_left _ _)
  have hSL : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp hWidth
  have hU : Tendsto (fun n ↦ U n / s n) atTop (𝓝 0) := by
    have hP := ((Real.continuous_sqrt.tendsto 0).comp hScale).add
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hSL))
    simp only [Real.sqrt_zero, zero_add] at hP
    refine hP.congr fun n ↦ ?_
    change Real.sqrt (M n / W n) + (Real.sqrt (s n))⁻¹ = U n / s n
    unfold U
    rw [Real.sqrt_div (hM n), add_div]
    change Real.sqrt (M n) / s n + (Real.sqrt (s n))⁻¹ =
      Real.sqrt (M n) / s n + Real.sqrt (s n) / s n
    congr 1
    apply (eq_div_iff (hs n).ne').mpr
    calc
      _ = (Real.sqrt (s n))⁻¹ * (Real.sqrt (s n)) ^ 2 :=
        congrArg ((Real.sqrt (s n))⁻¹ * ·) (Real.sq_sqrt (hs n).le).symm
      _ = _ := by field_simp [(Real.sqrt_pos.mpr (hs n)).ne']
  have hVeq : ∀ᶠ n in atTop, V n = U n := by
    filter_upwards [hU.eventually (Iio_mem_nhds zero_lt_one),
      (tendsto_openPathLogCubeCutoff_pow_div_sqrt hWidth 2).eventually (Iio_mem_nhds zero_lt_one)] with n hu ht
    have hUs := ((div_lt_iff₀ (hs n)).mp hu).le.trans_eq (one_mul _)
    have hTr : T n ≤ Real.sqrt (s n) :=
      Real.le_sqrt_of_sq_le (((div_lt_iff₀ (hs n)).mp ht).le.trans_eq (one_mul _))
    have hTU : T n ≤ U n := hTr.trans (le_add_of_nonneg_left (Real.sqrt_nonneg (M n)))
    change max (T n) (min (s n) (U n)) = U n
    rw [min_eq_right hUs, max_eq_right hTU]
  refine ⟨hU.congr' (hVeq.mono fun _ hn ↦ congrArg (· / _) hn.symm), ?_, ?_, ?_⟩
  · have h := (Real.continuous_sqrt.tendsto 0).comp hScale
    rw [Real.sqrt_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (hM n) (by positivity [hs n, hV n])) ?_ h
    filter_upwards [hVeq] with n hn
    change _ ≤ Real.sqrt (M n / W n)
    rw [Real.sqrt_div (hM n)]
    apply (div_le_iff₀ (mul_pos (hs n) (zero_lt_one.trans_le (hV n)))).mpr
    have hV' : Real.sqrt (M n) ≤ V n := by rw [hn]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    calc
      _ = Real.sqrt (M n) * Real.sqrt (M n) := by rw [← sq, Real.sq_sqrt (hM n)]
      _ ≤ Real.sqrt (M n) * V n := mul_le_mul_of_nonneg_left hV' (Real.sqrt_nonneg _)
      _ = _ := by
        change _ = (Real.sqrt (M n) / s n) * (s n * V n)
        field_simp [(hs n).ne']
  · refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (by unfold T; positivity [hM n, one_le_openPathLogCubeCutoff (hW n)])
      (by positivity [hs n])) ?_ (tendsto_openPathLogCubeCutoff_pow_div_sqrt hWidth 3)
    filter_upwards [hVeq] with n hn
    change _ ≤ T n ^ 3 / s n
    apply (div_le_iff₀ (mul_pos (hs n) (pow_pos (zero_lt_one.trans_le (hV n)) 2))).mpr
    have hV' : Real.sqrt (M n) ≤ V n := by rw [hn]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hV₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hV' 2
    rw [Real.sq_sqrt (hM n)] at hV₂
    refine (mul_le_mul_of_nonneg_right hV₂ (pow_nonneg (zero_le_one.trans (one_le_openPathLogCubeCutoff (hW n))) _)).trans_eq ?_
    field_simp [(hs n).ne']
    ring
  · intro j b hb
    apply tendsto_width_pow_mul_exp_neg_cutoff_sq_of_log_le hWidth j
    have h := ((isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))).tendsto_div_nhds_zero.comp hWidth).const_mul
      (((j + 1 : ℕ) : ℝ))
    simp only [Function.comp_def, ← Real.sqrt_eq_rpow, mul_zero] at h
    filter_upwards [hVeq, h.eventually (Iio_mem_nhds hb)] with n hn hf
    have hL := ((div_lt_iff₀ (hs n)).mp (by rw [mul_div_assoc]; exact hf :
      ((j + 1 : ℕ) : ℝ) * Real.log (W n) / s n < b)).le
    have hV' : Real.sqrt (s n) ≤ V n := by rw [hn]; exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have hV₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hV' 2
    rw [Real.sq_sqrt (hs n).le] at hV₂
    exact hL.trans (mul_le_mul_of_nonneg_left hV₂ hb.le)

end NHBandPoisson
