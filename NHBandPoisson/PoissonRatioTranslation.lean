module

public import NHBandPoisson.PoissonRatioIncrements

/-! The translation argument of Section 4.1, Step 4. The good set
is large for the tilted density, and the translate is integrated over
the entire increment space. No assumption of a finite tilted moment
is required for this implication. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem probeTranslate_mean {ρ : (Fin n → ℝ) → ℝ} (hp : ∀ y,0 < ρ y)
    {F : (Fin n → ℝ) → ℝ}
    (x : Fin n → ℝ) (G : Set (Fin n → ℝ)) {D : ℝ}
    (hg : (∫⁻ y,ENNReal.ofReal (ρ y) * ENNReal.ofReal (Real.exp (F y))) ≤
      2 * ∫⁻ y in G,ENNReal.ofReal (ρ y) * ENNReal.ofReal (Real.exp (F y)))
    (ht : ∀ y ∈ G,F y + D ≤ Real.log (ρ (y+x)) - Real.log (ρ y)) (hG : MeasurableSet G) :
    (∫⁻ y,ENNReal.ofReal (ρ y) * ENNReal.ofReal (Real.exp (F y))) ≤
      ENNReal.ofReal (2 * Real.exp (-D)) * ∫⁻ y,ENNReal.ofReal (ρ y) := by
  have he : (∫⁻ y in G,ENNReal.ofReal (ρ y) * ENNReal.ofReal (Real.exp (F y))) ≤
      ENNReal.ofReal (Real.exp (-D)) * ∫⁻ y,ENNReal.ofReal (ρ y) := by
    rw [← lintegral_add_right_eq_self (f:=fun y ↦ ENNReal.ofReal (ρ y)) x,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (setLIntegral_le_lintegral G _)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hG] with y hy
    rw [← ENNReal.ofReal_mul (hp _).le,← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hl : Real.log (ρ y) + F y ≤ -D + Real.log (ρ (y+x)) := by linarith [ht y hy]
    simpa only [Real.exp_add,Real.exp_log (hp _)] using Real.exp_le_exp.mpr hl
  refine hg.trans ((mul_le_mul_right he 2).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),mul_assoc]
  norm_num

theorem probeTranslate_marginal (k : ℕ) (z : ℂ) (r : Fin (n+1))
    {δ : ℝ} (hδ : 0<δ) (hq : ‖z‖^2 ∈ Icc 0 (1-δ)) (hWide : 12≤δ*((k:ℝ)+2))
    {F : (Fin n → ℝ) → ℝ} (hF : Measurable F)
    (x : Fin n → ℝ) (G : Set (Fin n → ℝ)) (hG : MeasurableSet G) {D : ℝ}
    (hg : (∫⁻ y,ENNReal.ofReal (Real.exp (F y)) ∂growingDensityPinnedMarginalBase k r (‖z‖^2)) ≤
      2 * ∫⁻ y in G,ENNReal.ofReal (Real.exp (F y)) ∂growingDensityPinnedMarginalBase k r (‖z‖^2))
    (ht : ∀ y ∈ G,F y + D ≤ Real.log (growingDensityPinnedMarginalWeight k r (‖z‖^2) (y+x)) -
      Real.log (growingDensityPinnedMarginalWeight k r (‖z‖^2) y)) :
    (∫⁻ y,ENNReal.ofReal (Real.exp (F y)) ∂growingDensityPinnedMarginalMeasure k r (‖z‖^2)) ≤
      ENNReal.ofReal (2 * Real.exp (-D)) := by
  let μ := growingDensityPinnedMarginalBase k r (‖z‖^2)
  let ρ := growingDensityPinnedMarginalWeight k r (‖z‖^2)
  have hm : Measurable ρ := measurable_growingDensityPinnedMarginalWeight k r hδ hq hWide
  have hp := growingDensityPinnedMarginalWeight_pos k r hδ hq hWide
  have hne := growingDensityPinnedMarginalBase_ne_zero_ne_top k z r hδ hq hWide
  have he : Measurable (fun y ↦ ENNReal.ofReal (Real.exp (F y))) :=
    (Real.continuous_exp.measurable.comp hF).ennreal_ofReal
  have hw : Measurable (fun y ↦ ENNReal.ofReal (ρ y)) := hm.ennreal_ofReal
  have htot : (∫⁻ y,ENNReal.ofReal (ρ y)) = μ univ := by
    rw [show μ = volume.withDensity (fun y ↦ ENNReal.ofReal (ρ y)) from rfl,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  unfold growingDensityPinnedMarginalBase at hg
  rw [lintegral_withDensity_eq_lintegral_mul _ hw he,setLIntegral_withDensity_eq_setLIntegral_mul _ hw he hG] at hg
  have h := probeTranslate_mean (F:=F) (D:=D) hp x G hg ht hG
  rw [htot] at h
  change (∫⁻ y,ENNReal.ofReal (Real.exp (F y)) ∂((μ univ)⁻¹ • μ)) ≤ _
  rw [lintegral_smul_measure,smul_eq_mul]
  change (μ univ)⁻¹ * (∫⁻ y,ENNReal.ofReal (Real.exp (F y))
    ∂volume.withDensity (fun y ↦ ENNReal.ofReal (ρ y))) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ hw he]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [mul_left_comm,ENNReal.inv_mul_cancel hne.1 hne.2,mul_one]

end NHBandPoisson

