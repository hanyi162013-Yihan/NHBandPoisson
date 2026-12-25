module

public import NHBandPoisson.GaussianRadial
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Lebesgue integration in the squared block-mass variable. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal

namespace NHBandPoisson

/-- Squared modulus pushes complex Lebesgue measure to `π` times Lebesgue
measure on the positive half-line. -/
theorem lintegral_squaredModulus_volume {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ z : ℂ, G (‖z‖ ^ 2)) = ENNReal.ofReal Real.pi * ∫⁻ t in Set.Ioi (0 : ℝ), G t := by
  let R (r : ℝ) := ENNReal.ofReal r * G (r ^ 2)
  have hR : Measurable R :=
    ENNReal.measurable_ofReal.mul (hG.comp (continuous_id.pow 2).measurable)
  rw [← Complex.lintegral_comp_polarCoord_symm]
  calc
    _ = ∫⁻ p : ℝ × ℝ in Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi, R p.1 := by
      apply lintegral_congr
      intro p
      dsimp [R]
      rw [Complex.norm_polarCoord_symm, sq_abs]
    _ = (∫⁻ r in Set.Ioi (0 : ℝ), R r) * ENNReal.ofReal (2 * Real.pi) := by
      change (∫⁻ p in Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi,
        R p.1 ∂(volume : Measure ℝ).prod volume) = _
      have hh : Measurable (fun p : ℝ × ℝ ↦ R p.1) := hR.comp measurable_fst
      rw [setLIntegral_prod _ hh.aemeasurable]
      simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add,
        ← two_mul]
      exact lintegral_mul_const _ hR
    _ = _ := by
      rw [← lintegral_mul_const _ hR, lintegral_Ioi_of_square G, ← lintegral_const_mul]
      · apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
        unfold R
        have hr₀ : 0 ≤ r := le_of_lt hr
        rw [ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) by norm_num),
          ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) by norm_num)]
        ac_rfl
      · exact (ENNReal.measurable_ofReal.comp (continuous_const.mul continuous_id).measurable).mul
          (hG.comp (continuous_id.pow 2).measurable)

theorem map_volume_squaredModulus :
    (volume : Measure ℂ).map (fun z ↦ ‖z‖ ^ 2) =
      ENNReal.ofReal Real.pi • (volume : Measure ℝ).restrict (Set.Ioi 0) := by
  ext S hS
  let G : ℝ → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  have hG : Measurable G := measurable_const.indicator hS
  have hG_apply (ν : Measure ℝ) : (∫⁻ t, G t ∂ν) = ν S := by
    simp only [G, lintegral_indicator_const hS, one_mul]
  have hm : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2) := ((continuous_norm (E := ℂ)).pow 2).measurable
  rw [← hG_apply ((volume : Measure ℂ).map (fun z ↦ ‖z‖ ^ 2)), Measure.smul_apply, smul_eq_mul,
    ← hG_apply ((volume : Measure ℝ).restrict (Set.Ioi 0)),
    lintegral_map hG hm]
  exact lintegral_squaredModulus_volume hG

end NHBandPoisson
