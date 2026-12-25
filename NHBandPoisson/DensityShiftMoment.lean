module

public import NHBandPoisson.DensityNormalization
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! The translation step for the endpoint-ratio exponential moment. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {n : ℕ}

/-- A density translation estimate on a set carrying half the tilted mass
controls the full tilted integral. -/
theorem lintegral_tilt_le_of_translation
    {ρ T : (Fin n → ℝ) → ℝ≥0∞} (hρ : Measurable ρ)
    {G : Set (Fin n → ℝ)} (hG : MeasurableSet G) (h : Fin n → ℝ)
    (C : ℝ≥0∞)
    (hHalf : (∫⁻ x, T x) ≤ 2 * ∫⁻ x in G, T x)
    (hTilt : ∀ x ∈ G, T x ≤ C * ρ (x + h)) :
    (∫⁻ x, T x) ≤ (2 * C) * ∫⁻ x, ρ x := by
  have hρ' : Measurable (fun x ↦ ρ (x + h)) := hρ.comp (measurable_id.add_const h)
  have hGbound : (∫⁻ x in G, T x) ≤ C * ∫⁻ x, ρ x := by
    calc
      _ ≤ ∫⁻ x in G, C * ρ (x + h) := setLIntegral_mono' hG hTilt
      _ = C * ∫⁻ x in G, ρ (x + h) := lintegral_const_mul _ hρ'
      _ ≤ C * ∫⁻ x, ρ (x + h) :=
        mul_le_mul_of_nonneg_left (lintegral_mono' Measure.restrict_le_self (le_refl _)) zero_le
      _ = _ := by rw [(measurePreserving_add_right volume h).lintegral_comp hρ]
  exact (hHalf.trans (mul_le_mul_of_nonneg_left hGbound zero_le)).trans_eq (mul_assoc _ _ _).symm

/-- Endpoint ratio as an exponential of the sum of open-chain increments. -/
noncomputable def endpointRatioPower (p : ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-p * ∑ i, x i))

theorem measurable_endpointRatioPower (p : ℝ) : Measurable (endpointRatioPower (n := n) p) := by
  unfold endpointRatioPower
  apply ENNReal.measurable_ofReal.comp
  apply Real.continuous_exp.measurable.comp
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i)

/-- The translation comparison yields the normalized endpoint moment used
in Lemma 3.2 once the seed set and density comparison have been established. -/
theorem lintegral_endpointRatioPower_le_of_translation
    {ρ : (Fin n → ℝ) → ℝ≥0∞} (hρ : Measurable ρ)
    (hρ₀ : (∫⁻ x, ρ x) ≠ 0) (hρfin : (∫⁻ x, ρ x) ≠ ∞)
    {G : Set (Fin n → ℝ)} (hG : MeasurableSet G) (h : Fin n → ℝ)
    (p : ℝ) (C : ℝ≥0∞)
    (hHalf : (∫⁻ x, ρ x * endpointRatioPower p x) ≤ 2 * ∫⁻ x in G, ρ x * endpointRatioPower p x)
    (hTilt : ∀ x ∈ G, ρ x * endpointRatioPower p x ≤ C * ρ (x + h)) :
    (∫⁻ x, endpointRatioPower p x ∂((∫⁻ y, ρ y)⁻¹ • volume.withDensity ρ)) ≤ 2 * C := by
  have hL := lintegral_tilt_le_of_translation hρ hG h C hHalf hTilt
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ hρ (measurable_endpointRatioPower p)]
  change ((∫⁻ y, ρ y)⁻¹) * (∫⁻ x, ρ x * endpointRatioPower p x) ≤ _
  calc
    _ ≤ ((∫⁻ y, ρ y)⁻¹) * ((2 * C) * ∫⁻ x, ρ x) := mul_le_mul_of_nonneg_left hL zero_le
    _ = _ := by rw [mul_left_comm, ENNReal.inv_mul_cancel hρ₀ hρfin, mul_one]

end NHBandPoisson
