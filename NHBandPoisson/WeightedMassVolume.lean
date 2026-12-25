module

public import NHBandPoisson.LogMassVolume
public import NHBandPoisson.UnitaryDirection

/-! The weighted Lebesgue pushforward used in the eigenline mass density. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal

namespace NHBandPoisson

/-- Lebesgue measure for a block after absorbing its constraint density factor. -/
noncomputable def weightedBlockVolume (n : ℕ) : Measure (Fin (n + 1) → ℂ) :=
  volume.withDensity (fun x ↦ (ENNReal.ofReal (directionLengthSq x ^ (n + 1)))⁻¹)

theorem lintegral_weightedBlockVolume_logRatio (n : ℕ) {m : ℝ} (hm : 0 < m)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x : Fin (n + 1) → ℂ, F (Real.log (directionLengthSq x) - Real.log m) ∂weightedBlockVolume n) =
      complexBlockMassConstant n * ∫⁻ t : ℝ, F t := by
  let G (t : ℝ) := (ENNReal.ofReal (t ^ (n + 1)))⁻¹ * F (Real.log t - Real.log m)
  have hG : Measurable G := by
    unfold G
    fun_prop
  have hW : Measurable (fun x : Fin (n + 1) → ℂ ↦ (ENNReal.ofReal (directionLengthSq x ^ (n + 1)))⁻¹) :=
    (ENNReal.measurable_ofReal.comp (continuous_directionLengthSq.pow _).measurable).inv
  have hFv : Measurable (fun x : Fin (n + 1) → ℂ ↦ F (Real.log (directionLengthSq x) - Real.log m)) :=
    hF.comp ((Real.measurable_log.comp continuous_directionLengthSq.measurable).sub_const _)
  rw [weightedBlockVolume, lintegral_withDensity_eq_lintegral_mul _ hW hFv]
  change (∫⁻ x : Fin (n + 1) → ℂ, G (∑ i, ‖x i‖ ^ 2)) = _
  rw [lintegral_complexBlockMass n hG, ← lintegral_logMassRatio m hm F]
  apply congrArg (complexBlockMassConstant n * ·)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  have ht₀ : 0 < t := ht
  unfold G
  rw [ENNReal.ofReal_pow ht₀.le, ENNReal.ofReal_pow ht₀.le, pow_succ,
    ENNReal.mul_inv (Or.inl (by simp [ht₀])) (Or.inr (by simp [ht₀])),
    ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (by simp [ht₀]) (by finiteness), one_mul]

/-- The log-ratio coordinates have constant Lebesgue density, independently of
the positive mass of the pinned block. -/
theorem map_weightedBlockVolume_logRatio (n : ℕ) {m : ℝ} (hm : 0 < m) :
    (weightedBlockVolume n).map (fun x ↦ Real.log (directionLengthSq x) - Real.log m) =
      complexBlockMassConstant n • (volume : Measure ℝ) := by
  ext S hS
  let F : ℝ → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  have hF : Measurable F := measurable_const.indicator hS
  have hFl (ν : Measure ℝ) : (∫⁻ t, F t ∂ν) = ν S := by
    simp only [F, lintegral_indicator_const hS, one_mul]
  have hm' : Measurable (fun x : Fin (n + 1) → ℂ ↦ Real.log (directionLengthSq x) - Real.log m) :=
    (Real.measurable_log.comp continuous_directionLengthSq.measurable).sub_const _
  rw [← hFl ((weightedBlockVolume n).map _), Measure.smul_apply, smul_eq_mul,
    ← hFl (volume : Measure ℝ), lintegral_map hF hm']
  exact lintegral_weightedBlockVolume_logRatio n hm hF

instance (n : ℕ) : SigmaFinite (weightedBlockVolume n) := by
  have he := map_weightedBlockVolume_logRatio n (m := 1) zero_lt_one
  have hs : SigmaFinite (complexBlockMassConstant n • (volume : Measure ℝ)) := by
    rw [← withDensity_const]
    exact SigmaFinite.withDensity_of_ne_top' (fun _ ↦ complexBlockMassConstant_ne_top n)
  rw [← he] at hs
  have hm : Measurable (fun x : Fin (n + 1) → ℂ ↦ Real.log (directionLengthSq x) - Real.log 1) :=
    (Real.measurable_log.comp continuous_directionLengthSq.measurable).sub_const _
  exact SigmaFinite.of_map _ hm.aemeasurable hs

/-- Radially integrate the pinned block, whose mass is one plus the sum of
the squared moduli of its free coordinates. -/
theorem lintegral_weightedPinnedBlockVolume (n : ℕ) :
    (∫⁻ x : Fin (n + 1) → ℂ, (ENNReal.ofReal ((1 + directionLengthSq x) ^ (n + 2)))⁻¹) =
      complexBlockMassConstant n * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  let G (t : ℝ) := (ENNReal.ofReal ((1 + t) ^ (n + 2)))⁻¹
  have hG : Measurable G := by unfold G; fun_prop
  change (∫⁻ x : Fin (n + 1) → ℂ, G (∑ i, ‖x i‖ ^ 2)) = _
  rw [lintegral_complexBlockMass n hG, ← lintegral_pinnedMassFactor]
  apply congrArg (complexBlockMassConstant n * ·)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  have ht₀ : 0 < t := ht
  exact (ENNReal.ofReal_div_of_pos (by positivity : 0 < (1 + t) ^ (n + 2))).symm

end NHBandPoisson
