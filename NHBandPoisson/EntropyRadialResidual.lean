module

public import NHBandPoisson.CenteredSphericalEntropy
public import NHBandPoisson.ScaledGammaMassMoments

/-! The radial contribution left after entropy linearization is a
square-integrable error of order inverse width in mean square. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

def entropyRadialResidual (n : ℕ) (a : ℝ) : ℝ :=
  Real.sqrt (((n + 1 : ℕ) : ℝ)) *
    (a * Real.log a - a + 1 + a * (sphericalEntropyDeficitMean n - sphericalEntropyDeficitLimit))

theorem continuous_entropyRadialResidual (n : ℕ) : Continuous (entropyRadialResidual n) :=
  (((Real.continuous_mul_log.sub continuous_id).add continuous_const).add
    (continuous_id.mul continuous_const)).const_mul _

theorem entropyRadialResidual_sq_le (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    let w := (((n + 1 : ℕ) : ℝ))
    entropyRadialResidual n a ^ 2 ≤ 2 * w * ((a - 1) ^ 4 + a ^ 2 / w ^ 2) := by
  intro w
  have hw : 0 < w := by dsimp [w]; positivity
  let b := a * Real.log a - a + 1
  let c := a * (sphericalEntropyDeficitMean n - sphericalEntropyDeficitLimit)
  have hb₀ : 0 ≤ b := by
    dsimp [b]
    linarith [Real.self_sub_one_le_mul_log ha]
  have hb₁ : b ≤ (a - 1) ^ 2 := by
    by_cases h : a = 0
    · simp [b, h]
    · dsimp [b]
      nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (lt_of_le_of_ne ha (Ne.symm h))) ha]
  have hb : b ^ 2 ≤ (a - 1) ^ 4 := by
    have h := pow_le_pow_left₀ hb₀ hb₁ 2
    simpa only [← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using h
  have hd : (sphericalEntropyDeficitMean n - sphericalEntropyDeficitLimit) ^ 2 ≤ (w ^ 2)⁻¹ := by
    rw [← inv_pow]
    refine (sq_le_sq).mpr ?_
    rw [abs_of_nonneg (inv_nonneg.mpr hw.le)]
    exact abs_sphericalEntropyDeficitMean_sub_limit_le_inv n
  have hc : c ^ 2 ≤ a ^ 2 / w ^ 2 := by
    dsimp [c]
    rw [mul_pow, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)
  change (Real.sqrt w * (b + c)) ^ 2 ≤ _
  rw [mul_pow, Real.sq_sqrt hw.le]
  calc
    _ ≤ w * (2 * (b ^ 2 + c ^ 2)) := mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (b - c)]) hw.le
    _ ≤ w * (2 * ((a - 1) ^ 4 + a ^ 2 / w ^ 2)) := by gcongr
    _ = _ := by ring

theorem integrable_entropyRadialResidual_sq (n : ℕ) :
    Integrable (fun a ↦ entropyRadialResidual n a ^ 2) (scaledGammaMassLaw n) := by
  let w := (((n + 1 : ℕ) : ℝ))
  have hBound : Integrable (fun a : ℝ ↦ 2 * w * ((a - 1) ^ 4 + a ^ 2 / w ^ 2)) (scaledGammaMassLaw n) :=
    ((integrable_scaledGammaMassLaw_centered_four n).add
      ((integrable_scaledGammaMassLaw_pow n 2).div_const _)).const_mul _
  refine hBound.mono' ((continuous_entropyRadialResidual n).pow 2).aestronglyMeasurable ?_
  filter_upwards [ae_scaledGammaMassLaw_pos n] with a ha
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact entropyRadialResidual_sq_le n ha.le

theorem memLp_entropyRadialResidual_two (n : ℕ) :
    MemLp (entropyRadialResidual n) 2 (scaledGammaMassLaw n) :=
  (memLp_two_iff_integrable_sq (continuous_entropyRadialResidual n).aestronglyMeasurable).mpr
    (integrable_entropyRadialResidual_sq n)

theorem integral_entropyRadialResidual_sq_le (n : ℕ) :
    (∫ a, entropyRadialResidual n a ^ 2 ∂scaledGammaMassLaw n) ≤ 22 / (((n + 1 : ℕ) : ℝ)) := by
  let w := (((n + 1 : ℕ) : ℝ))
  have hw₁ : 1 ≤ w := by dsimp [w]; exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hw : 0 < w := zero_lt_one.trans_le hw₁
  have hA := integrable_scaledGammaMassLaw_centered_four n
  have hB := (integrable_scaledGammaMassLaw_pow n 2).div_const (w ^ 2)
  have hLe := integral_mono_ae (integrable_entropyRadialResidual_sq n) ((hA.add hB).const_mul (2 * w))
    ((ae_scaledGammaMassLaw_pos n).mono fun a ha ↦ entropyRadialResidual_sq_le n ha.le)
  apply hLe.trans
  change (∫ a, 2 * w * ((a - 1) ^ 4 + a ^ 2 / w ^ 2) ∂scaledGammaMassLaw n) ≤ 22 / w
  rw [integral_const_mul, integral_add hA hB, integral_div,
    integral_scaledGammaMassLaw_centered_four, integral_scaledGammaMassLaw_sq]
  change 2 * w * ((3 * w ^ 2 + 6 * w) / w ^ 4 + (1 + w⁻¹) / w ^ 2) ≤ 22 / w
  have hExact : 2 * w * ((3 * w ^ 2 + 6 * w) / w ^ 4 + (1 + w⁻¹) / w ^ 2) =
      8 * w⁻¹ + 14 * (w⁻¹) ^ 2 := by field_simp; ring
  have hi : w⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw₁
  rw [hExact, div_eq_mul_inv]
  nlinarith [mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hw.le)]

theorem tendsto_integral_entropyRadialResidual_sq :
    Tendsto (fun n ↦ ∫ a, entropyRadialResidual n a ^ 2 ∂scaledGammaMassLaw n) atTop (𝓝 0) := by
  have hW : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h := (tendsto_inv_atTop_zero.comp hW).const_mul (22 : ℝ)
  rw [mul_zero] at h
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun n ↦ ?_) h
  simpa only [Function.comp_def, div_eq_mul_inv] using integral_entropyRadialResidual_sq_le n

end NHBandPoisson
