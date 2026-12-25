module

public import NHBandPoisson.ComplexMassVolume
public import NHBandPoisson.GaussianRegression
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Fractional inverse moments of a shifted circular Gaussian. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators Interval

namespace NHBandPoisson

/-- Real powers with a fixed exponent are Borel, including at the origin. -/
theorem measurable_realRpow_const (q : ℝ) : Measurable (fun t : ℝ ↦ t ^ q) := by
  let G (t : ℝ) := Real.exp (Real.log t * q)
  have hG : Measurable G := Real.measurable_exp.comp (Real.measurable_log.mul_const q)
  have hE : (fun t : ℝ ↦ t ^ q) =
      fun t ↦ if t = 0 then (0 : ℝ) ^ q else if 0 < t then G t else G t * Real.cos (q * Real.pi) := by
    funext t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · simp [G, ht.ne, not_lt_of_ge ht.le, Real.rpow_def_of_neg ht]
    · simp
    · simp [G, ht.ne', ht, Real.rpow_def_of_pos ht]
  rw [hE]
  exact Measurable.ite (measurableSet_singleton _) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) hG (hG.mul_const _))

private theorem lintegral_Ioo_rpow_neg {q v : ℝ} (hq : q < 1) (hv : 0 < v) :
    (∫⁻ t in Set.Ioo 0 v, ENNReal.ofReal (t ^ (-q))) = ENNReal.ofReal (v ^ (1 - q) / (1 - q)) := by
  have hr : -1 < -q := by linarith
  have hI : IntegrableOn (fun t : ℝ ↦ t ^ (-q)) (Set.Ioo 0 v) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hv).mpr hr
  have hpos : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 v)] fun t : ℝ ↦ t ^ (-q) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := v))] with t ht
    exact Real.rpow_nonneg ht.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hI hpos, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hv.le, integral_rpow (Or.inl hr)]
  congr 1
  rw [Real.zero_rpow (by linarith : -q + 1 ≠ 0), sub_zero, show -q + 1 = 1 - q by ring]

theorem lintegral_nearPole_volume (z₀ : ℂ) {q v : ℝ} (hq : q < 1) (hv : 0 < v) :
    (∫⁻ z in {z : ℂ | ‖z - z₀‖ ^ 2 < v}, ENNReal.ofReal ((‖z - z₀‖ ^ 2) ^ (-q))) =
      ENNReal.ofReal Real.pi * ENNReal.ofReal (v ^ (1 - q) / (1 - q)) := by
  let G (t : ℝ) := (Set.Iio v).indicator (fun s : ℝ ↦ ENNReal.ofReal (s ^ (-q))) t
  have hG : Measurable G :=
    (ENNReal.measurable_ofReal.comp (measurable_realRpow_const _)).indicator measurableSet_Iio
  have hn : Measurable (fun z : ℂ ↦ ‖z - z₀‖ ^ 2) :=
    ((continuous_id.sub continuous_const).norm.pow 2).measurable
  have hS : MeasurableSet {z : ℂ | ‖z - z₀‖ ^ 2 < v} := measurableSet_lt hn measurable_const
  have hF : Measurable (fun z : ℂ ↦ G (‖z‖ ^ 2)) :=
    hG.comp ((continuous_norm (E := ℂ)).pow 2).measurable
  rw [← lintegral_indicator hS]
  have hEq (z : ℂ) : ({z : ℂ | ‖z - z₀‖ ^ 2 < v}).indicator
      (fun w : ℂ ↦ ENNReal.ofReal ((‖w - z₀‖ ^ 2) ^ (-q))) z = G (‖z - z₀‖ ^ 2) := by
    by_cases h : ‖z - z₀‖ ^ 2 < v <;> simp [G, h]
  simp_rw [hEq]
  have ht := (measurePreserving_add_right (volume : Measure ℂ) (-z₀)).lintegral_comp hF
  rw [show (fun z : ℂ ↦ G (‖z - z₀‖ ^ 2)) = (fun z : ℂ ↦ G (‖z + -z₀‖ ^ 2)) by simp only [sub_eq_add_neg], ht, lintegral_squaredModulus_volume hG]
  unfold G
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hU : Set.Iio v ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 v := by ext t; simp [and_comm]
  rw [hU, lintegral_Ioo_rpow_neg hq hv]

/-- A circular Gaussian of mean-square modulus `2σ` has a finite
inverse-distance moment of every order `2q < 2`, uniformly in the pole. -/
theorem lintegral_circularGaussian_inverseSquaredPower_le {σ : ℝ≥0}
    (hσ : 0 < σ) (z₀ : ℂ) {q : ℝ} (hq₀ : 0 < q) (hq : q < 1) :
    (∫⁻ z, ENNReal.ofReal ((‖z - z₀‖ ^ 2) ^ (-q)) ∂circularGaussian σ) ≤
      ENNReal.ofReal ((1 + (1 - q)⁻¹) * (2 * (σ : ℝ)) ^ (-q)) := by
  let v := 2 * (σ : ℝ)
  let μ := circularGaussian σ
  let U : Set ℂ := {z | ‖z - z₀‖ ^ 2 < v}
  let H (z : ℂ) := ENNReal.ofReal ((‖z - z₀‖ ^ 2) ^ (-q))
  have hv : 0 < v := by dsimp [v]; positivity
  have hNorm : Measurable (fun z : ℂ ↦ ‖z - z₀‖ ^ 2) :=
    ((continuous_id.sub continuous_const).norm.pow 2).measurable
  have hH : Measurable H := ENNReal.measurable_ofReal.comp ((measurable_realRpow_const (-q)).comp hNorm)
  have hU : MeasurableSet U := measurableSet_lt hNorm measurable_const
  have hFar : (∫⁻ z in Uᶜ, H z ∂μ) ≤ ENNReal.ofReal (v ^ (-q)) := by
    calc
      _ ≤ ∫⁻ _z in Uᶜ, ENNReal.ofReal (v ^ (-q)) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hU.compl] with z hz
        apply ENNReal.ofReal_le_ofReal
        exact Real.rpow_le_rpow_of_nonpos hv (le_of_not_gt hz) (neg_nonpos.mpr hq₀.le)
      _ ≤ _ := by
        rw [setLIntegral_const]
        exact (mul_le_mul_of_nonneg_left prob_le_one zero_le).trans_eq (mul_one _)
  have hNear : (∫⁻ z in U, H z ∂μ) ≤ ENNReal.ofReal ((1 - q)⁻¹ * v ^ (-q)) := by
    have hρ (z : ℂ) : circularGaussianDensity σ z ≤ ENNReal.ofReal ((v * Real.pi)⁻¹) := by
      rw [circularGaussianDensity_eq_ofReal hσ]
      apply ENNReal.ofReal_le_ofReal
      have h := circularGaussianDensityReal_le_at_zero σ z
      simpa [circularGaussianDensityReal, v, mul_comm Real.pi (σ : ℝ), mul_assoc] using h
    unfold μ
    rw [circularGaussian_eq_withDensity hσ.ne', setLIntegral_withDensity_eq_setLIntegral_mul _
      (measurable_circularGaussianDensity σ) hH hU]
    calc
      _ ≤ ∫⁻ z in U, ENNReal.ofReal ((v * Real.pi)⁻¹) * H z := by
        exact lintegral_mono fun z ↦ mul_le_mul_of_nonneg_right (hρ z) zero_le
      _ = ENNReal.ofReal ((1 - q)⁻¹ * v ^ (-q)) := by
        rw [lintegral_const_mul _ hH]
        have h := lintegral_nearPole_volume z₀ hq hv
        change ENNReal.ofReal ((v * Real.pi)⁻¹) * (∫⁻ z in U, H z) = _
        rw [h, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hpow : v ^ (1 - q) = v * v ^ (-q) := by
          rw [sub_eq_add_neg, Real.rpow_add hv, Real.rpow_one]
        rw [hpow]
        field_simp [hv.ne', Real.pi_ne_zero, (show 1 - q ≠ 0 by linarith)]
  change (∫⁻ z, H z ∂μ) ≤ ENNReal.ofReal ((1 + (1 - q)⁻¹) * v ^ (-q))
  rw [← lintegral_add_compl H hU]
  refine (add_le_add hNear hFar).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- Component variance of a Gaussian row evaluated on fixed coefficients. -/
noncomputable def gaussianRowActionVariance {J : Type*} [Fintype J] (σ : ℝ≥0) (a : J → ℂ) : ℝ≥0 :=
  ∑ j, σ * ‖a j‖₊ ^ 2

theorem gaussianRowActionVariance_pos {J : Type*} [Fintype J] {σ : ℝ≥0}
    (hσ : 0 < σ) {a : J → ℂ} (ha : ∃ j, a j ≠ 0) : 0 < gaussianRowActionVariance σ a := by
  obtain ⟨j, hj⟩ := ha
  have hs : 0 < σ * ‖a j‖₊ ^ 2 := mul_pos hσ (pow_pos (by exact_mod_cast (norm_pos_iff.mpr hj)) _)
  exact hs.trans_le (Finset.single_le_sum (f := fun i ↦ σ * ‖a i‖₊ ^ 2) (fun _ _ ↦ zero_le) (Finset.mem_univ j))

theorem map_gaussianRowAction_circularGaussian {J : Type*} [Fintype J] (σ : ℝ≥0) (a : J → ℂ) :
    (Measure.pi (fun _ : J ↦ circularGaussian σ)).map (gaussianRowAction a) =
      circularGaussian (gaussianRowActionVariance σ a) :=
  circularGaussian_weighted_sum (fun _ ↦ σ) a

/-- Apply the inverse-moment bound to a prescribed linear action of a
Gaussian row. -/
theorem lintegral_gaussianRowAction_inverseSquaredPower_le {J : Type*} [Fintype J]
    {σ : ℝ≥0} (hσ : 0 < σ) (a : J → ℂ) (ha : ∃ j, a j ≠ 0) (z₀ : ℂ)
    {q : ℝ} (hq₀ : 0 < q) (hq : q < 1) :
    (∫⁻ x, ENNReal.ofReal ((‖gaussianRowAction a x - z₀‖ ^ 2) ^ (-q))
      ∂Measure.pi (fun _ : J ↦ circularGaussian σ)) ≤
      ENNReal.ofReal ((1 + (1 - q)⁻¹) *
        (2 * (σ : ℝ) * ∑ j, ‖a j‖ ^ 2) ^ (-q)) := by
  let F (z : ℂ) := ENNReal.ofReal ((‖z - z₀‖ ^ 2) ^ (-q))
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    ((measurable_realRpow_const (-q)).comp ((continuous_id.sub continuous_const).norm.pow 2).measurable)
  have hp := gaussianRowActionVariance_pos hσ ha
  change (∫⁻ x, F (gaussianRowAction a x) ∂_) ≤ _
  rw [← lintegral_map hF (continuous_gaussianRowAction a).measurable, map_gaussianRowAction_circularGaussian]
  have he : (2 : ℝ) * (gaussianRowActionVariance σ a : ℝ) = 2 * (σ : ℝ) * ∑ j, ‖a j‖ ^ 2 := by
    unfold gaussianRowActionVariance
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simpa only [he] using lintegral_circularGaussian_inverseSquaredPower_le hp z₀ hq₀ hq

end NHBandPoisson
