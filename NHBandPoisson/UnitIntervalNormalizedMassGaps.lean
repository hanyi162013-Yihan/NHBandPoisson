module

public import NHBandPoisson.CriticalRingMassStatistics

/-! A nonconstant nonnegative mass profile of mean one has positive
participation and entropy gaps. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

theorem unitIntervalPathMean_one : unitIntervalPathMean (1 : C(unitInterval, ℝ)) = 1 := by
  rw [unitIntervalPathMean_eq_integral]
  simp [integral_const]

theorem unitIntervalPathMean_pos_of_nonneg_of_ne_zero (f : C(unitInterval, ℝ))
    (hf : ∀ t, 0 ≤ f t) (hne : f ≠ 0) : 0 < unitIntervalPathMean f := by
  let P := projIcc 0 1 (show (0 : ℝ) ≤ 1 from zero_le_one)
  let F (x : ℝ) := f (P x)
  have hI : Integrable F unitIntervalUniformReal := by
    simpa only [F, P, ContinuousMap.one_apply, mul_one] using
      integrable_unitIntervalPathProduct f (1 : C(unitInterval, ℝ))
  have hNonneg : 0 ≤ F := fun x ↦ hf (P x)
  rw [unitIntervalPathMean_eq_integral]
  change 0 < ∫ x, F x ∂unitIntervalUniformReal
  by_contra! hZero
  have h := le_antisymm hZero (integral_nonneg hNonneg)
  have hAE := (integral_eq_zero_iff_of_nonneg hNonneg hI).mp h
  change F =ᵐ[(volume : Measure ℝ).restrict (Icc 0 1)] (0 : ℝ → ℝ) at hAE
  have hC : (Icc (0 : ℝ) 1) ⊆ closure (interior (Icc (0 : ℝ) 1)) := by
    rw [closure_interior_Icc zero_ne_one]
  have hEq := Measure.eqOn_of_ae_eq hAE (f.continuous.comp continuous_projIcc).continuousOn
    continuous_const.continuousOn hC
  apply hne
  ext t
  have ht := hEq t.property
  change f (P (t : ℝ)) = 0 at ht
  rw [show P (t : ℝ) = t from projIcc_of_mem _ t.property] at ht
  exact ht

theorem unitIntervalPathMean_normalizedExponentialPath (a : ℝ) (f : C(unitInterval, ℝ)) :
    unitIntervalPathMean (unitIntervalNormalizedExponentialPath a f) = 1 := by
  rw [unitIntervalNormalizedExponentialPath, map_smul, smul_eq_mul,
    inv_mul_cancel₀ (unitIntervalPathMean_exponentialPath_pos a f).ne']

theorem unitIntervalNormalizedExponentialPath_pos (a : ℝ) (f : C(unitInterval, ℝ))
    (t : unitInterval) : 0 < unitIntervalNormalizedExponentialPath a f t := by
  change 0 < (unitIntervalPathMean (exponentialPath a f))⁻¹ * Real.exp (a * f t)
  exact mul_pos (inv_pos.mpr (unitIntervalPathMean_exponentialPath_pos a f)) (Real.exp_pos _)

theorem unitIntervalMassStatistics_gaps_pos (f : C(unitInterval, ℝ))
    (hF : ∀ t, 0 ≤ f t) (hMean : unitIntervalPathMean f = 1) (hne : f ≠ 1) :
    1 < (unitIntervalMassStatistics f).1 ∧ 0 < (unitIntervalMassStatistics f).2 := by
  let A := (f - 1) ^ 2
  let B := massEntropyDensityPath f - f + 1
  have hA (t : unitInterval) : A t = (f t - 1) ^ 2 := by
    simp only [A, ContinuousMap.pow_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply]
  have hB (t : unitInterval) : B t = f t * Real.log (f t) - f t + 1 := rfl
  have hAN : A ≠ 0 := by
    intro h
    apply hne
    ext t
    have ht : A t = 0 := by rw [h, ContinuousMap.zero_apply]
    rw [hA] at ht
    have hz : f t - 1 = 0 := by
      by_contra hh
      exact pow_ne_zero 2 hh ht
    exact sub_eq_zero.mp hz
  have hBN : B ≠ 0 := by
    intro h
    apply hne
    ext t
    by_contra ht
    have hPos := Real.self_sub_one_lt_mul_log (hF t) ht
    have hZero : B t = 0 := by rw [h, ContinuousMap.zero_apply]
    rw [hB] at hZero
    linarith
  have ha : 0 < unitIntervalPathMean A := unitIntervalPathMean_pos_of_nonneg_of_ne_zero A
    (fun t ↦ by rw [hA]; exact sq_nonneg _) hAN
  have hb : 0 < unitIntervalPathMean B := unitIntervalPathMean_pos_of_nonneg_of_ne_zero B
    (fun t ↦ by rw [hB]; linarith only [Real.self_sub_one_le_mul_log (hF t)]) hBN
  have hAeq : A = f ^ 2 - (2 : ℝ) • f + 1 := by
    ext t
    rw [hA]
    simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.pow_apply,
      ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul]
    ring
  rw [hAeq, map_add, map_sub, map_smul, hMean, unitIntervalPathMean_one, smul_eq_mul] at ha
  dsimp only [B] at hb
  rw [map_add, map_sub, hMean, unitIntervalPathMean_one] at hb
  exact ⟨by dsimp only [unitIntervalMassStatistics]; linarith only [ha],
    by dsimp only [unitIntervalMassStatistics]; linarith only [hb]⟩

end NHBandPoisson
