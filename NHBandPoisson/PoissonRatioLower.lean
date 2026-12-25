module

public import NHBandPoisson.PoissonRatioExpectation

/-! Section 4.1. A lower exponential moment bound by translating a set of
large mass for the original increment law. We evaluate both the weight
and the exponential test at the translated point. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {n : ℕ}

/-- Translate a set of at least half the original mass. The exponential
moment is allowed to be infinite in this estimate. -/
theorem probeTranslate_marginal_lower (k : ℕ) (z : ℂ) (r : Fin (n+1))
    {δ : ℝ} (hδ : 0 < δ) (hq : ‖z‖^2 ∈ Icc 0 (1-δ)) (hWide : 12 ≤ δ*((k:ℝ)+2))
    {F : (Fin n → ℝ) → ℝ} (hF : Measurable F)
    (x : Fin n → ℝ) (G : Set (Fin n → ℝ)) (hG : MeasurableSet G) {D : ℝ}
    (hg : growingDensityPinnedMarginalBase k r (‖z‖^2) univ ≤
      2 * growingDensityPinnedMarginalBase k r (‖z‖^2) G)
    (ht : ∀ y ∈ G, D ≤ Real.log (growingDensityPinnedMarginalWeight k r (‖z‖^2) (y+x)) -
      Real.log (growingDensityPinnedMarginalWeight k r (‖z‖^2) y) + F (y+x)) :
    ENNReal.ofReal (Real.exp D / 2) ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (F y)) ∂growingDensityPinnedMarginalMeasure k r (‖z‖^2) := by
  let μ := growingDensityPinnedMarginalBase k r (‖z‖^2)
  let ρ := growingDensityPinnedMarginalWeight k r (‖z‖^2)
  have hw : Measurable (fun y ↦ ENNReal.ofReal (ρ y)) :=
    (measurable_growingDensityPinnedMarginalWeight k r hδ hq hWide).ennreal_ofReal
  have hp : ∀ y, 0 < ρ y := growingDensityPinnedMarginalWeight_pos k r hδ hq hWide
  have hne := growingDensityPinnedMarginalBase_ne_zero_ne_top k z r hδ hq hWide
  have he : Measurable (fun y ↦ ENNReal.ofReal (Real.exp (F y))) := hF.exp.ennreal_ofReal
  have hTranslate : ENNReal.ofReal (Real.exp D) * μ G ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (F y)) ∂μ := by
    rw [show μ = volume.withDensity (fun y ↦ ENNReal.ofReal (ρ y)) from rfl,
      withDensity_apply _ hG, lintegral_withDensity_eq_lintegral_mul _ hw he,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [Pi.mul_apply]
    rw [← lintegral_add_right_eq_self (f:=fun y ↦
        ENNReal.ofReal (ρ y) * ENNReal.ofReal (Real.exp (F y))) x]
    refine le_trans ?_ (setLIntegral_le_lintegral G _)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hG] with y hy
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (hp _).le]
    apply ENNReal.ofReal_le_ofReal
    have hl : D + Real.log (ρ y) ≤ Real.log (ρ (y+x)) + F (y+x) := by
      have h : D ≤ Real.log (ρ (y+x)) - Real.log (ρ y) + F (y+x) := ht y hy
      linarith
    simpa only [Real.exp_add, Real.exp_log (hp _)] using Real.exp_le_exp.mpr hl
  have hHalf : ENNReal.ofReal (Real.exp D / 2) * μ univ ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (F y)) ∂μ := by
    refine (mul_le_mul_of_nonneg_left hg bot_le).trans (le_trans (le_of_eq ?_) hTranslate)
    rw [← mul_assoc, ← show ENNReal.ofReal 2 = (2:ℝ≥0∞) by norm_num,
      ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by norm_num)]
  change _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (F y)) ∂((μ univ)⁻¹ • μ)
  rw [lintegral_smul_measure, smul_eq_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hHalf bot_le)
  rw [mul_left_comm, ENNReal.inv_mul_cancel hne.1 hne.2, mul_one]

/-- The law of the increments expresses the matrix exponential moment
as a normalized marginal integral. -/
theorem openColumnLogRatio_ofReal_integral (k : ℕ) (r j : Fin (n+1)) (a : Fin (k+2)) (z : ℂ)
    {δ p : ℝ} (hδ : 0 < δ) (hq : ‖z‖^2 ∈ Icc 0 (1-δ)) (hWide : 12 ≤ δ*((k:ℝ)+2))
    (hInt : Integrable (fun X ↦ Real.exp (-p*openColumnLogRatio (r,a) j z X))
      (openMatrixLaw (k+2) (n+1))) :
    ENNReal.ofReal (∫ X, Real.exp (-p*openColumnLogRatio (r,a) j z X)
      ∂openMatrixLaw (k+2) (n+1)) =
      ∫⁻ y, probeTiltTest r j p y ∂growingDensityPinnedMarginalMeasure k r (‖z‖^2) := by
  have hW : 0 < k+2 := by omega
  rw [ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
    ← probeKernelIncrement_law k z r a hδ hq hWide (measurable_probeTiltTest r j p)]
  apply lintegral_congr_ae
  filter_upwards [ae_growingDensityOpenPinnedRowCandidate_coords_ne_zero hW z (r,a)] with X hX
  have hm := blockMass_pos_of_coords_ne_zero hW _ hX
  unfold openColumnLogRatio probeTiltTest
  dsimp only
  rw [probeLogRatio_kernel hm, Real.log_div (hm _).ne' (hm _).ne']

/-- Lower bound on the moment of the deleted-row log ratio, with the
half-mass hypothesis in exactly the zero-tilt form. -/
theorem openColumnLogRatio_integral_lower (k : ℕ) (r j : Fin (n+1)) (a : Fin (k+2)) (z : ℂ)
    {δ p D : ℝ} (hδ : 0 < δ) (hq : ‖z‖^2 ∈ Icc 0 (1-δ)) (hWide : 12 ≤ δ*((k:ℝ)+2))
    (hInt : Integrable (fun X ↦ Real.exp (-p*openColumnLogRatio (r,a) j z X))
      (openMatrixLaw (k+2) (n+1)))
    (x : Fin n → ℝ) (G : Set (Fin n → ℝ)) (hG : MeasurableSet G)
    (hg : (∫⁻ y, probeTiltTest r j 0 y ∂growingDensityPinnedMarginalBase k r (‖z‖^2)) ≤
      2 * ∫⁻ y in G, probeTiltTest r j 0 y ∂growingDensityPinnedMarginalBase k r (‖z‖^2))
    (ht : ∀ y ∈ G, D ≤ Real.log (growingDensityPinnedMarginalWeight k r (‖z‖^2) (y+x)) -
      Real.log (growingDensityPinnedMarginalWeight k r (‖z‖^2) y) - p*probeLogRatio r j (y+x)) :
    Real.exp D / 2 ≤ ∫ X, Real.exp (-p*openColumnLogRatio (r,a) j z X)
      ∂openMatrixLaw (k+2) (n+1) := by
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ Real.exp_nonneg _)).mp
  rw [openColumnLogRatio_ofReal_integral k r j a z hδ hq hWide hInt]
  refine probeTranslate_marginal_lower k z r hδ hq hWide
    (show Measurable (fun y ↦ -p * probeLogRatio r j y) from
      (continuous_probeLogRatio r j).measurable.const_mul _) x G hG ?_ ?_
  · simpa only [probeTiltTest, neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
      lintegral_const, one_mul, Measure.restrict_apply_univ] using hg
  · intro y hy
    simpa only [sub_eq_add_neg, neg_mul] using ht y hy

end NHBandPoisson
