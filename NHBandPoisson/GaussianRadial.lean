module

public import NHBandPoisson.EntryDensity
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Probability.Distributions.Exponential

/-! The squared modulus of a circular Gaussian has an exponential law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

/-- Substitute the square of a positive radius for a positive variable. -/
theorem lintegral_Ioi_of_square (G : ℝ → ℝ≥0∞) :
    (∫⁻ t in Set.Ioi (0 : ℝ), G t) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * r) * G (r ^ 2) := by
  let D (r : ℝ) : ℝ →L[ℝ] ℝ := (2 * r) • ContinuousLinearMap.id ℝ ℝ
  have hD (r : ℝ) : HasFDerivAt (fun t : ℝ ↦ t ^ 2) (D r) r := by
    have hh : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
      simpa only [pow_two, two_mul, one_mul, mul_one, id_eq] using
        ((hasDerivAt_id' r).fun_mul (hasDerivAt_id' r))
    convert hh.hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro s
    change (2 * r) * s = s * (2 * r)
    exact mul_comm _ _
  have hinj : Set.InjOn (fun r : ℝ ↦ r ^ 2) (Set.Ioi 0) := by
    intro r hr s hs he
    exact le_antisymm ((sq_le_sq₀ hr.le hs.le).1 he.le) ((sq_le_sq₀ hs.le hr.le).1 he.ge)
  have hset : (fun r : ℝ ↦ r ^ 2) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact sq_pos_of_pos hr
    · intro ht
      exact ⟨Real.sqrt t, Real.sqrt_pos_of_pos ht, Real.sq_sqrt ht.le⟩
  have hdet (r : ℝ) : (D r).det = 2 * r := by
    change LinearMap.det ((2 * r) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) = _
    rw [LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure ℝ)
    measurableSet_Ioi (fun r _ ↦ (hD r).hasFDerivWithinAt) hinj G
  rw [hset] at h
  rw [h]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
  rw [hdet, abs_of_nonneg (mul_nonneg (by norm_num) hr.le)]

private theorem lintegral_squaredModulus_circularGaussian {σ : ℝ≥0} (hσ : 0 < σ)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ z, G (‖z‖ ^ 2) ∂circularGaussian σ) =
      ∫⁻ t, exponentialPDF ((2 * (σ : ℝ))⁻¹) t * G t := by
  let rate : ℝ := (2 * (σ : ℝ))⁻¹
  have hrate : 0 < rate := by unfold rate; positivity
  have hρ (z : ℂ) : circularGaussianDensity σ z =
      ENNReal.ofReal (rate / Real.pi * Real.exp (-(rate * ‖z‖ ^ 2))) := by
    rw [circularGaussianDensity_eq_radial hσ]
    have hcoef : (2 * Real.pi * (σ : ℝ))⁻¹ = rate / Real.pi := by
      unfold rate
      field_simp [Real.pi_ne_zero]
    rw [hcoef]
    congr 3
    unfold rate
    ring
  have hm : Measurable (fun z : ℂ ↦ G (‖z‖ ^ 2)) :=
    hG.comp ((continuous_norm (E := ℂ)).pow 2).measurable
  let R (r : ℝ) := ENNReal.ofReal r *
    ENNReal.ofReal (rate / Real.pi * Real.exp (-(rate * r ^ 2))) * G (r ^ 2)
  have hR : Measurable R := by
    have hE : Continuous (fun r : ℝ ↦ rate / Real.pi * Real.exp (-(rate * r ^ 2))) := by fun_prop
    exact ((ENNReal.measurable_ofReal.mul (ENNReal.measurable_ofReal.comp hE.measurable))).mul
      (hG.comp (continuous_id.pow 2).measurable)
  have hρG : (∫⁻ z, G (‖z‖ ^ 2) ∂circularGaussian σ) =
      ∫⁻ z : ℂ, circularGaussianDensity σ z * G (‖z‖ ^ 2) := by
    rw [circularGaussian_eq_withDensity hσ.ne',
      lintegral_withDensity_eq_lintegral_mul _ (measurable_circularGaussianDensity σ) hm]
    rfl
  rw [hρG, ← Complex.lintegral_comp_polarCoord_symm]
  calc
    _ = ∫⁻ p : ℝ × ℝ in Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi, R p.1 := by
      apply lintegral_congr
      intro p
      dsimp [R]
      rw [hρ, Complex.norm_polarCoord_symm, sq_abs, mul_assoc]
    _ = (∫⁻ r in Set.Ioi (0 : ℝ), R r) * ENNReal.ofReal (2 * Real.pi) := by
      change (∫⁻ p in Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi,
        R p.1 ∂(volume : Measure ℝ).prod volume) = _
      have hh : AEMeasurable (fun p : ℝ × ℝ ↦ R p.1)
          ((volume : Measure ℝ).prod volume) := (hR.comp measurable_fst).aemeasurable
      rw [setLIntegral_prod _ hh.restrict]
      simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add,
        ← two_mul]
      exact lintegral_mul_const _ hR
    _ = ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * r) * (exponentialPDF rate (r ^ 2) * G (r ^ 2)) := by
      rw [← lintegral_mul_const _ hR]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
      have hr₀ : 0 < r := hr
      unfold R
      rw [exponentialPDF_of_nonneg (sq_nonneg r)]
      calc
        _ = (ENNReal.ofReal r * ENNReal.ofReal (rate / Real.pi * Real.exp (-(rate * r ^ 2))) *
            ENNReal.ofReal (2 * Real.pi)) * G (r ^ 2) := by ac_rfl
        _ = _ := by
          have he : r * (rate / Real.pi * Real.exp (-(rate * r ^ 2))) * (2 * Real.pi) =
              (2 * r) * (rate * Real.exp (-(rate * r ^ 2))) := by
            field_simp [Real.pi_ne_zero]
          rw [← ENNReal.ofReal_mul hr₀.le, ← ENNReal.ofReal_mul (by positivity), he,
            ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r), mul_assoc]
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), exponentialPDF rate t * G t :=
      (lintegral_Ioi_of_square (fun t ↦ exponentialPDF rate t * G t)).symm
    _ = _ := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr_ae
      have h : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [h] with t ht
      rcases lt_or_gt_of_ne ht with hn | hp
      · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from not_lt_of_ge hn.le),
          exponentialPDF_of_neg hn, zero_mul]
      · rw [Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from hp)]

/-- The squared modulus has exponential rate equal to the reciprocal of the
mean-square modulus of the circular Gaussian. -/
theorem circularGaussian_map_norm_sq {σ : ℝ≥0} (hσ : 0 < σ) :
    (circularGaussian σ).map (fun z ↦ ‖z‖ ^ 2) = expMeasure ((2 * (σ : ℝ))⁻¹) := by
  ext S hS
  let G : ℝ → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  have hG : Measurable G := measurable_const.indicator hS
  have h1 (ν : Measure ℝ) : (∫⁻ t, G t ∂ν) = ν S := by
    simp only [G, lintegral_indicator_const hS, one_mul]
  rw [← h1 ((circularGaussian σ).map (fun z ↦ ‖z‖ ^ 2)), ← h1 (expMeasure _)]
  change (∫⁻ t, G t ∂((circularGaussian σ).map (fun z ↦ ‖z‖ ^ 2))) = _
  have hn : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2) := (continuous_norm (E := ℂ)).pow 2 |>.measurable
  rw [lintegral_map hG hn, lintegral_squaredModulus_circularGaussian hσ hG]
  change _ = ∫⁻ t, G t ∂((volume : Measure ℝ).withDensity (exponentialPDF ((2 * (σ : ℝ))⁻¹)))
  have hp : Measurable (exponentialPDF ((2 * (σ : ℝ))⁻¹)) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal _)
  exact (lintegral_withDensity_eq_lintegral_mul (volume : Measure ℝ) hp hG).symm

end NHBandPoisson
