module

public import NHBandPoisson.SphericalEntropyExactVariance
public import NHBandPoisson.SphericalPowerEntropyRadial

/-! Tilted gamma moments evaluate the mixed product of the entropy
and power radial residuals. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

def scaledGammaMoment (n k : ℕ) : ℝ :=
  (((n + k).factorial : ℝ) / (n.factorial : ℝ)) / (((n + 1 : ℕ) : ℝ)) ^ k

theorem scaledGammaMoment_pos (n k : ℕ) : 0 < scaledGammaMoment n k := by
  unfold scaledGammaMoment
  positivity

theorem scaledGammaMoment_zero (n : ℕ) : scaledGammaMoment n 0 = 1 := by
  simp [scaledGammaMoment, show (n.factorial : ℝ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n]

theorem scaledGammaMoment_succ (n k : ℕ) :
    let w : ℝ := ((n + 1 : ℕ) : ℝ)
    scaledGammaMoment n (k + 1) = scaledGammaMoment n k * (w + (k : ℝ)) / w := by
  intro w
  have hw : w ≠ 0 := by dsimp [w]; positivity
  unfold scaledGammaMoment
  rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  change ((↑((n + k + 1) : ℕ) * ((n + k).factorial : ℝ)) / (n.factorial : ℝ)) / (w ^ k * w) =
    (((n + k).factorial : ℝ) / (n.factorial : ℝ)) / w ^ k * (w + (k : ℝ)) / w
  have he : ((n + k + 1 : ℕ) : ℝ) = w + (k : ℝ) := by simp [w, Nat.cast_add]; ring
  rw [he]
  field_simp [hw]

theorem scaledGammaMoment_one (n : ℕ) : scaledGammaMoment n 1 = 1 := by
  rw [← Nat.zero_add 1, scaledGammaMoment_succ, scaledGammaMoment_zero, Nat.cast_zero,
    add_zero, one_mul, div_self (by positivity)]

theorem integral_scaledGammaMassLaw_pow_exact (n k : ℕ) :
    (∫ a : ℝ, a ^ k ∂scaledGammaMassLaw n) = scaledGammaMoment n k := by
  let w : ℝ := ((n + 1 : ℕ) : ℝ)
  have hM : Measurable (fun x : ℝ ↦ x / w) := measurable_id.div_const _
  have hP : Measurable (fun a : ℝ ↦ a ^ k) := measurable_id.pow_const _
  change (∫ a : ℝ, a ^ k ∂(gammaMeasure (n + 1) 1).map (fun x ↦ x / w)) = _
  rw [integral_map hM.aemeasurable hP.aestronglyMeasurable]
  simp only [Function.comp_apply, div_pow, integral_div, integral_gammaNatShape_pow, scaledGammaMoment, w]

theorem sphericalPowerMomentMean_mul_scaledGammaMoment (n k : ℕ) :
    sphericalPowerMomentMean n k * scaledGammaMoment n k = (k.factorial : ℝ) := by
  have hw : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hk : ((n + k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + k)
  unfold sphericalPowerMomentMean sphericalPowerMomentFactor scaledGammaMoment
  field_simp [hw, hn, hk]

set_option maxHeartbeats 1500000 in
theorem integral_scaledGammaMassLaw_pow_mul_entropyRadialResidual (n k : ℕ) :
    let w : ℝ := ((n + 1 : ℕ) : ℝ)
    (∫ a, a ^ k * entropyRadialResidual n a ∂scaledGammaMassLaw n) =
      Real.sqrt w * (scaledGammaMoment n (k + 1) *
        ((harmonic (n + k + 1) : ℝ) - (harmonic (n + 1) : ℝ) - 1) + scaledGammaMoment n k) := by
  intro w
  let μ := gammaMeasure (n + 1) 1
  let c := (harmonic (n + 1) : ℝ) - Real.eulerMascheroniConstant + 1
  have hw : 0 < w := by dsimp [w]; positivity
  have hM : Measurable (fun x : ℝ ↦ x / w) := measurable_id.div_const _
  have hF : Measurable (fun a : ℝ ↦ a ^ k * entropyRadialResidual n a) :=
    (measurable_id.pow_const _).mul (continuous_entropyRadialResidual n).measurable
  change (∫ a, a ^ k * entropyRadialResidual n a ∂μ.map (fun x ↦ x / w)) = _
  rw [integral_map hM.aemeasurable hF.aestronglyMeasurable]
  have hP : (fun x : ℝ ↦ (x / w) ^ k * entropyRadialResidual n (x / w)) =ᵐ[μ]
      fun x ↦ Real.sqrt w * (x ^ (k + 1) * (Real.log x - c) / w ^ (k + 1) + x ^ k / w ^ k) := by
    filter_upwards [ae_gammaNatShape_pos n] with x hx
    rw [entropyRadialResidual_eq_gamma_log n hx]
    change (x / w) ^ k * (Real.sqrt w * (x * (Real.log x - c) / w + 1)) = _
    rw [div_pow, pow_succ x, pow_succ w]
    field_simp [hw.ne']
  rw [integral_congr_ae hP, integral_const_mul,
    integral_add ((integrable_gammaNatShape_pow_mul_centeredLog n (k + 1) c).div_const _)
      ((integrable_gammaNatShape_pow n k).div_const _), integral_div, integral_div,
    integral_gammaNatShape_pow_mul_centeredLog, integral_gammaNatShape_pow]
  congr 1
  unfold scaledGammaMoment
  rw [show n + (k + 1) = n + k + 1 by omega]
  dsimp [c]
  ring

theorem integral_entropyRadialResidual_exact (n : ℕ) :
    (∫ a, entropyRadialResidual n a ∂scaledGammaMassLaw n) = 0 := by
  have h := integral_scaledGammaMassLaw_pow_mul_entropyRadialResidual n 0
  simpa only [pow_zero, one_mul, Nat.add_zero, Nat.zero_add, sub_self, zero_sub, scaledGammaMoment_one,
    scaledGammaMoment_zero, mul_neg, mul_one, neg_add_cancel, mul_zero] using h

theorem integral_id_mul_entropyRadialResidual_exact (n : ℕ) :
    (∫ a, a * entropyRadialResidual n a ∂scaledGammaMassLaw n) = 0 := by
  let w : ℝ := ((n + 1 : ℕ) : ℝ)
  have hw : w ≠ 0 := by dsimp [w]; positivity
  have hw' : w + 1 ≠ 0 := by dsimp [w]; positivity
  have h := integral_scaledGammaMassLaw_pow_mul_entropyRadialResidual n 1
  simp only [pow_one, scaledGammaMoment_one] at h
  rw [h, scaledGammaMoment_succ, scaledGammaMoment_one, one_mul, Nat.cast_one, harmonic_succ (n + 1)]
  simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
  have he : ((n + 1 + 1 : ℕ) : ℝ) = w + 1 := by rw [Nat.cast_add, Nat.cast_one]
  rw [he]
  change Real.sqrt w * ((w + 1) / w *
    ((harmonic (n + 1) : ℝ) + (w + 1)⁻¹ - (harmonic (n + 1) : ℝ) - 1) + 1) = 0
  field_simp [hw, hw']
  ring

set_option maxHeartbeats 1600000 in
theorem integral_entropyRadialResidual_mul_powerRadialResidual (n k : ℕ) :
    let w : ℝ := ((n + 1 : ℕ) : ℝ)
    (∫ a, entropyRadialResidual n a * powerRadialResidual n k a ∂scaledGammaMassLaw n) =
      (k.factorial : ℝ) * ((w + (k : ℝ)) * ((harmonic (n + k + 1) : ℝ) - (harmonic (n + 1) : ℝ)) - (k : ℝ)) := by
  intro w
  let μ := scaledGammaMassLaw n
  let R := entropyRadialResidual n
  let m := sphericalPowerMomentMean n k
  let f := (k.factorial : ℝ)
  have hw : 0 < w := by dsimp [w]; positivity
  have hR : Integrable R μ := (memLp_entropyRadialResidual_two n).integrable one_le_two
  have hRP (j : ℕ) : Integrable (fun a : ℝ ↦ a ^ j * R a) μ :=
    (memLp_scaledGammaMassLaw_pow_two n j).integrable_mul (memLp_entropyRadialResidual_two n)
  have h₁ : Integrable (fun a : ℝ ↦ a * R a) μ := by simpa only [pow_one] using hRP 1
  have he (a : ℝ) : R a * powerRadialResidual n k a =
      Real.sqrt w * ((m * (a ^ k * R a) - f * R a) - ((k : ℝ) * f) * (a * R a - R a)) := by
    unfold powerRadialResidual
    change R a * (Real.sqrt w * (m * a ^ k - f - (k : ℝ) * f * (a - 1))) = _
    ring
  simp_rw [← show R = entropyRadialResidual n from rfl, he]
  rw [integral_const_mul]
  have hA := integral_sub ((hRP k).const_mul m) (hR.const_mul f)
  have hB := integral_sub (((hRP k).const_mul m).sub (hR.const_mul f)) ((h₁.sub hR).const_mul ((k : ℝ) * f))
  simp only [Pi.sub_apply] at hB
  rw [hB, hA, integral_const_mul, integral_const_mul, integral_const_mul, integral_sub h₁ hR]
  change Real.sqrt w * ((m * _ - f * (∫ a, entropyRadialResidual n a ∂μ)) -
    ((k : ℝ) * f) * ((∫ a, a * entropyRadialResidual n a ∂μ) - ∫ a, entropyRadialResidual n a ∂μ)) = _
  rw [integral_id_mul_entropyRadialResidual_exact, integral_entropyRadialResidual_exact]
  simp only [mul_zero, sub_zero]
  rw [show (∫ a, a ^ k * R a ∂μ) = _ from integral_scaledGammaMassLaw_pow_mul_entropyRadialResidual n k,
    scaledGammaMoment_succ]
  let M := scaledGammaMoment n k
  let d := (harmonic (n + k + 1) : ℝ) - (harmonic (n + 1) : ℝ)
  change Real.sqrt w * (m * (Real.sqrt w * (M * (w + (k : ℝ)) / w * (d - 1) + M))) =
    f * ((w + (k : ℝ)) * d - (k : ℝ))
  calc
    _ = (Real.sqrt w) ^ 2 * (m * (M * (w + (k : ℝ)) / w * (d - 1) + M)) := by ring
    _ = (m * M) * ((w + (k : ℝ)) * d - (k : ℝ)) := by
      rw [Real.sq_sqrt hw.le]
      field_simp [hw.ne']
      ring
    _ = _ := by rw [sphericalPowerMomentMean_mul_scaledGammaMoment]

end NHBandPoisson
