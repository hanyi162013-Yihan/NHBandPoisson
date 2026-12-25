module

public import NHBandPoisson.GaussianProjectiveChart
public import NHBandPoisson.BlockMassVolume
public import NHBandPoisson.DependentRowProduct
public import NHBandPoisson.UnitaryDirection
public import Mathlib.Probability.Distributions.Gamma

/-! The block masses of the Gaussian projective reference before
dividing by their common radial coordinate. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

theorem gammaPDF_natShape_one {k : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    gammaPDF (k+1) 1 t =
      ((k.factorial : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (t^k * Real.exp (-t)) := by
  rw [gammaPDF_of_nonneg ht, Real.one_rpow, Real.Gamma_nat_eq_factorial, add_sub_cancel_right,
    Real.rpow_natCast, one_mul, one_div, mul_assoc,
    ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)), ENNReal.ofReal_natCast]

/-- Squared Euclidean length in a standard Gaussian block of positive
width has a gamma law with shape equal to the width and rate one. -/
theorem lintegral_standardGaussianBlockMass (k : ℕ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v, F (directionLengthSq v) ∂Measure.pi (fun _ : Fin (k+1) ↦ circularGaussian (1/2))) =
      ∫⁻ t, F t ∂gammaMeasure (k+1) 1 := by
  let J := Fin (k+1)
  let ν := Measure.pi (fun _ : J ↦ circularGaussian (1/2))
  let g (t : ℝ) := ENNReal.ofReal (Real.exp (-t)) * F t
  let p : ℝ≥0∞ := ENNReal.ofReal ((Real.pi⁻¹)^(k+1))
  have hg : Measurable g := (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
    measurable_id.neg)).mul hF
  have hn : Measurable (fun v : J → ℂ ↦ F (directionLengthSq v)) :=
    hF.comp continuous_directionLengthSq.measurable
  have hσ : (1/2 : ℝ≥0) ≠ 0 := by norm_num
  have hfin (_ : J) : IsFiniteMeasure ((volume : Measure ℂ).withDensity (circularGaussianDensity (1/2))) := by
    rw [← circularGaussian_eq_withDensity hσ]
    infer_instance
  have hν : ν = volume.withDensity (fun v : J → ℂ ↦ ∏ j, circularGaussianDensity (1/2) (v j)) := by
    unfold ν
    simp_rw [circularGaussian_eq_withDensity hσ]
    exact pi_eq_withDensity_prod (fun _ : J ↦ circularGaussianDensity _) (fun _ ↦
      measurable_circularGaussianDensity _) hfin
  have hD : Measurable (fun v : J → ℂ ↦ ∏ j, circularGaussianDensity (1/2) (v j)) :=
    Finset.measurable_fun_prod _ fun j _ ↦
      (measurable_circularGaussianDensity _).comp (measurable_pi_apply j)
  have hP (v : J → ℂ) : (∏ j, circularGaussianDensity (1/2) (v j)) =
      p * ENNReal.ofReal (Real.exp (-directionLengthSq v)) := by
    have hp : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
    simp_rw [circularGaussianDensity_half]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ mul_nonneg hp (Real.exp_nonneg _)),
      ← ENNReal.ofReal_mul (pow_nonneg hp _), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, Finset.sum_neg_distrib, directionLengthSq]
  change (∫⁻ v, F (directionLengthSq v) ∂ν) = _
  rw [hν, lintegral_withDensity_eq_lintegral_mul _ hD hn]
  simp only [hP]
  change (∫⁻ v : J → ℂ, (p * ENNReal.ofReal (Real.exp (-directionLengthSq v))) * F (directionLengthSq v)) = _
  simp_rw [mul_assoc]
  change (∫⁻ v : J → ℂ, p * g (directionLengthSq v)) = _
  have hgn : Measurable (fun v : J → ℂ ↦ g (directionLengthSq v)) :=
    hg.comp continuous_directionLengthSq.measurable
  rw [lintegral_const_mul _ hgn]
  change p * (∫⁻ v : Fin (k+1) → ℂ, g (∑ j, ‖v j‖^2)) = _
  rw [lintegral_complexBlockMass k hg, ← mul_assoc]
  have hπ : (ENNReal.ofReal Real.pi)^ (k+1) ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
  have hC : p * complexBlockMassConstant k = ((k.factorial : ℕ) : ℝ≥0∞)⁻¹ := by
    unfold p complexBlockMassConstant
    rw [ENNReal.ofReal_pow (inv_nonneg.mpr Real.pi_pos.le), ENNReal.ofReal_inv_of_pos Real.pi_pos,
      ← ENNReal.inv_pow, ← mul_assoc, ENNReal.inv_mul_cancel hπ (by finiteness), one_mul]
  have hPDF : Measurable (gammaPDF (k+1) 1) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)
  rw [hC, gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hPDF hF]
  let c : ℝ≥0∞ := ((k.factorial : ℕ) : ℝ≥0∞)⁻¹
  have hmg : Measurable (fun t ↦ ENNReal.ofReal (t^k) * g t) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const k)).mul hg
  rw [← lintegral_const_mul c hmg, ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr_ae
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne] with t ht
  change _ = gammaPDF (k+1) 1 t * F t
  by_cases ht' : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht'), gammaPDF_natShape_one ht'.le]
    unfold g c
    rw [ENNReal.ofReal_mul (pow_nonneg ht'.le _)]
    ac_rfl
  · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht'),
      gammaPDF_of_neg (lt_of_le_of_ne (le_of_not_gt ht') ht),zero_mul]

theorem standardGaussianBlockMass_map (k : ℕ) :
    (Measure.pi (fun _ : Fin (k+1) ↦ circularGaussian (1/2))).map directionLengthSq =
      gammaMeasure (k+1) 1 := by
  ext S hS
  have hI : Measurable (S.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hS
  have h := lintegral_standardGaussianBlockMass k (F := S.indicator (1 : ℝ → ℝ≥0∞))
    hI
  calc
    _ = ∫⁻ t, S.indicator (1 : ℝ → ℝ≥0∞) t ∂(Measure.pi
        (fun _ : Fin (k+1) ↦ circularGaussian (1/2))).map directionLengthSq :=
      (lintegral_indicator_one hS).symm
    _ = _ := (lintegral_map hI continuous_directionLengthSq.measurable).trans
      (h.trans (lintegral_indicator_one hS))

/-- The squared masses of the ambient Gaussian blocks are independent
gamma variables. -/
theorem standardGaussianBlockMasses_map (k ℓ : ℕ) :
    (Measure.pi (fun _ : Site (k+1) ℓ ↦ circularGaussian (1/2))).map blockMass =
      Measure.pi (fun _ : Fin ℓ ↦ gammaMeasure (k+1) 1) := by
  let e := MeasurableEquiv.curry (Fin ℓ) (Fin (k+1)) ℂ
  let L (x : Fin ℓ → Fin (k+1) → ℂ) (b : Fin ℓ) := directionLengthSq (x b)
  have hL : Measurable L := measurable_pi_iff.mpr fun b ↦
    continuous_directionLengthSq.measurable.comp (measurable_pi_apply b)
  have h : blockMass (W := k+1) (ℓ := ℓ) = L ∘ e := rfl
  rw [h, ← Measure.map_map hL e.measurable,
    (measurePreserving_curry_const (I := Fin ℓ) (J := Fin (k+1)) (circularGaussian (1/2))).map_eq]
  change ((Measure.pi (fun _ : Fin ℓ ↦ Measure.pi (fun _ : Fin (k+1) ↦ circularGaussian (1/2)))).map
    (fun x b ↦ directionLengthSq (x b))) = _
  rw [Measure.pi_map_pi (fun _ ↦ continuous_directionLengthSq.measurable.aemeasurable)]
  simp only [standardGaussianBlockMass_map]

end NHBandPoisson
