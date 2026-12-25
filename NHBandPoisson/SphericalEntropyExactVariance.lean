module

public import NHBandPoisson.GammaLogVariance
public import NHBandPoisson.ExponentialEntropyVariance

/-! The logarithmic moments of the gamma radius give the exact
variance of the entropy deficit at every positive spherical width. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory

namespace NHBandPoisson

theorem entropyRadialResidual_eq_gamma_log (n : ℕ) {x : ℝ} (hx : 0 < x) :
    let w : ℝ := ((n + 1 : ℕ) : ℝ)
    let c := (harmonic (n + 1) : ℝ) - Real.eulerMascheroniConstant + 1
    entropyRadialResidual n (x / w) = Real.sqrt w * (x * (Real.log x - c) / w + 1) := by
  intro w c
  have hw : 0 < w := by dsimp [w]; positivity
  unfold entropyRadialResidual sphericalEntropyDeficitMean sphericalEntropyDeficitLimit
  change Real.sqrt w * (x / w * Real.log (x / w) - x / w + 1 +
    x / w * ((1 + Real.log w - (harmonic (n + 1) : ℝ)) - (1 - Real.eulerMascheroniConstant))) = _
  rw [Real.log_div hx.ne' hw.ne']
  dsimp [c]
  ring

set_option maxHeartbeats 1800000 in
theorem integral_entropyRadialResidual_sq_exact (n : ℕ) :
    (∫ a, entropyRadialResidual n a ^ 2 ∂scaledGammaMassLaw n) =
      ((((n + 1 : ℕ) : ℝ)) + 1) * (Real.pi ^ 2 / 6 - harmonicSecond (n + 1)) - 1 := by
  let w : ℝ := ((n + 1 : ℕ) : ℝ)
  let μ := gammaMeasure (n + 1) 1
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  let c := (harmonic (n + 1) : ℝ) - Real.eulerMascheroniConstant + 1
  let F (x : ℝ) := x * (Real.log x - c)
  have hw : 0 < w := by dsimp [w]; positivity
  have hw₁ : w + 1 ≠ 0 := by linarith
  have hF : Integrable F μ := by
    simpa only [pow_one, F, μ] using integrable_gammaNatShape_pow_mul_centeredLog n 1 c
  have hFSq : Integrable (fun x ↦ F x ^ 2) μ := by
    simpa only [F, μ, mul_pow] using integrable_gammaNatShape_pow_mul_centeredLog_sq n 2 c
  have hFac₁ : ((n + 1).factorial : ℝ) / (n.factorial : ℝ) = w := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_div_cancel_right₀ _ (by exact_mod_cast Nat.factorial_ne_zero n)]
  have hFac₂ : ((n + 2).factorial : ℝ) / (n.factorial : ℝ) = w * (w + 1) := by
    rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, mul_div_assoc, hFac₁]
    simp only [Nat.cast_add, Nat.cast_one, w]
    ring
  have hH : (harmonic (n + 2) : ℝ) =
      (harmonic (n + 1) : ℝ) + (w + 1)⁻¹ := by
    rw [show n + 2 = (n + 1) + 1 by omega, harmonic_succ]
    norm_num [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, w]
  have hHS : harmonicSecond (n + 2) = harmonicSecond (n + 1) + ((w + 1)⁻¹) ^ 2 := by
    rw [show n + 2 = (n + 1) + 1 by omega, harmonicSecond_succ, Nat.cast_add, Nat.cast_one]
  have hMean : (∫ x, F x ∂μ) = -w := by
    have h := integral_gammaNatShape_pow_mul_centeredLog n 1 c
    rw [hFac₁] at h
    simp only [pow_one] at h
    change (∫ x, F x ∂μ) = _ at h
    rw [h]
    dsimp [c]
    ring
  have hSecond : (∫ x, F x ^ 2 ∂μ) =
      w * (w - 1) + w * (w + 1) * (Real.pi ^ 2 / 6 - harmonicSecond (n + 1)) := by
    simp only [F, mul_pow, μ]
    rw [integral_gammaNatShape_pow_mul_centeredLog_sq n 2 c, hFac₂, hH, hHS]
    dsimp [c]
    field_simp [hw₁]
    ring
  have hRes : ∀ᵐ x ∂μ, entropyRadialResidual n (x / w) ^ 2 = w * (F x / w + 1) ^ 2 := by
    filter_upwards [ae_gammaNatShape_pos n] with x hx
    rw [entropyRadialResidual_eq_gamma_log n hx, mul_pow, Real.sq_sqrt hw.le]
  change (∫ a, entropyRadialResidual n a ^ 2 ∂μ.map (fun x ↦ x / w)) = _
  have hM : Measurable (fun x : ℝ ↦ x / w) := measurable_id.div_const w
  have hE : Measurable (fun a : ℝ ↦ entropyRadialResidual n a ^ 2) :=
    (continuous_entropyRadialResidual n).measurable.pow_const 2
  rw [integral_map hM.aemeasurable hE.aestronglyMeasurable, integral_congr_ae hRes, integral_const_mul]
  have hExpand (x : ℝ) : (F x / w + 1) ^ 2 = (F x ^ 2 / w ^ 2 + 2 * (F x / w)) + 1 := by ring
  simp_rw [hExpand]
  have e₁ := integral_add (hFSq.div_const (w ^ 2)) ((hF.div_const w).const_mul 2)
  have e₂ := integral_add ((hFSq.div_const (w ^ 2)).add ((hF.div_const w).const_mul 2)) (integrable_const (1 : ℝ))
  simp only [Pi.add_apply] at e₂
  rw [e₂, e₁, integral_const_mul, integral_div, integral_div, hMean, hSecond, integral_const, probReal_univ, one_smul]
  change w * _ = (w + 1) * _ - 1
  field_simp [hw.ne']
  ring

theorem integral_centeredSphericalEntropyFluctuation_sq_exact (n : ℕ) :
    let w : ℝ := ((n + 1 : ℕ) : ℝ)
    (∫ u, centeredSphericalEntropyFluctuation n u ^ 2 ∂sphericalCoordinateShareLaw (n + 1)) =
      w * (harmonicSecond (n + 1) - Real.pi ^ 2 / 6 + 2 * (Real.pi ^ 2 / 6 - 1) / (w + 1)) := by
  intro w
  have hw : 0 < w := by dsimp [w]; positivity
  have hw₁ : w + 1 ≠ 0 := by linarith
  have hM := exponentialEntropyScoreVariance_eq_sphericalSecondMoment n
  rw [exponentialEntropyScoreVariance_eq, integral_entropyRadialResidual_sq_exact] at hM
  change Real.pi ^ 2 / 3 - 3 =
    (1 + w⁻¹) * (∫ u, centeredSphericalEntropyFluctuation n u ^ 2 ∂sphericalCoordinateShareLaw (n + 1)) +
    ((w + 1) * (Real.pi ^ 2 / 6 - harmonicSecond (n + 1)) - 1) at hM
  apply mul_left_cancel₀ (show 1 + w⁻¹ ≠ 0 by positivity)
  calc
    _ = Real.pi ^ 2 / 3 - 2 - (w + 1) * (Real.pi ^ 2 / 6 - harmonicSecond (n + 1)) := by linarith
    _ = _ := by field_simp [hw.ne', hw₁]; ring

theorem variance_sphericalEntropyDeficit_exact (n : ℕ) :
    let w : ℝ := ((n + 1 : ℕ) : ℝ)
    variance sphericalEntropyDeficit (sphericalCoordinateShareLaw (n + 1)) =
      harmonicSecond (n + 1) - Real.pi ^ 2 / 6 + 2 * (Real.pi ^ 2 / 6 - 1) / (w + 1) := by
  intro w
  have hw : 0 < w := by dsimp [w]; positivity
  have hV := variance_eq_sub (memLp_centeredSphericalEntropyFluctuation_two n)
  change variance (centeredSphericalEntropyFluctuation n) (sphericalCoordinateShareLaw (n + 1)) =
    (∫ u, centeredSphericalEntropyFluctuation n u ^ 2 ∂sphericalCoordinateShareLaw (n + 1)) -
      (∫ u, centeredSphericalEntropyFluctuation n u ∂sphericalCoordinateShareLaw (n + 1)) ^ 2 at hV
  rw [integral_centeredSphericalEntropyFluctuation, zero_pow (by decide), sub_zero,
    integral_centeredSphericalEntropyFluctuation_sq_exact] at hV
  unfold centeredSphericalEntropyFluctuation at hV
  rw [variance_const_mul, variance_sub_const (memLp_sphericalEntropyDeficit_two n).aestronglyMeasurable,
    Real.sq_sqrt hw.le] at hV
  exact mul_left_cancel₀ hw.ne' hV

end NHBandPoisson
