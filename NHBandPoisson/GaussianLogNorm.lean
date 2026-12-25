module

public import NHBandPoisson.GaussianInverseMoment
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Uniform logarithmic integrability near a Gaussian pole and for
univariate polynomial evaluations. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

noncomputable def negativeLogNorm (x : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (-Real.log ‖x‖)

theorem measurable_negativeLogNorm : Measurable negativeLogNorm :=
  ENNReal.measurable_ofReal.comp (Real.measurable_log.comp continuous_norm.measurable).neg

@[simp] theorem negativeLogNorm_zero : negativeLogNorm 0=0 := by simp [negativeLogNorm]

theorem negativeLogNorm_mul_le (x y : ℂ) :
    negativeLogNorm (x*y)≤negativeLogNorm x+negativeLogNorm y := by
  by_cases hx : x=0
  · subst x
    simp
  · by_cases hy : y=0
    · subst y
      simp
    · unfold negativeLogNorm
      rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy),neg_add]
      exact ENNReal.ofReal_add_le

theorem negativeLogNorm_multiset_prod_le (s : Multiset ℂ) :
    negativeLogNorm s.prod≤(s.map negativeLogNorm).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [negativeLogNorm]
  | cons x s ih =>
    simp only [Multiset.prod_cons,Multiset.map_cons,Multiset.sum_cons]
    exact (negativeLogNorm_mul_le x s.prod).trans (add_le_add le_rfl ih)

noncomputable def gaussianNegativeLogBound (σ : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal ((1+(1-(1/2 : ℝ))⁻¹)*(2*(σ : ℝ))^(-(1/2 : ℝ)))

theorem negativeLogNorm_le_inversePower (x : ℂ) :
    negativeLogNorm x≤ENNReal.ofReal ((‖x‖^2)^(-(1/2 : ℝ))) := by
  by_cases hx : x=0
  · subst x
    simp
  · have hr : 0<‖x‖ := norm_pos_iff.mpr hx
    unfold negativeLogNorm
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.rpow_natCast_mul hr.le 2,show ((2:ℕ):ℝ)*(-(1/2 : ℝ))=(-1:ℝ) by norm_num,
      Real.rpow_neg_one,← Real.log_inv]
    exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hr)).trans (sub_le_self _ zero_le_one)

theorem lintegral_negativeLogNorm_gaussian_sub_le {σ : ℝ≥0} (hσ : 0<σ) (r : ℂ) :
    (∫⁻ z, negativeLogNorm (z-r) ∂circularGaussian σ) ≤ gaussianNegativeLogBound σ := by
  refine (lintegral_mono (fun z ↦ negativeLogNorm_le_inversePower (z-r))).trans ?_
  exact lintegral_circularGaussian_inverseSquaredPower_le hσ r (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (1/2:ℝ)<1)

theorem measurable_multiset_negativeLogNorm_sub (s : Multiset ℂ) :
    Measurable (fun z : ℂ ↦ (s.map (fun r ↦ negativeLogNorm (z-r))).sum) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    exact (measurable_negativeLogNorm.comp (measurable_id.sub_const x)).add ih

theorem lintegral_multiset_negativeLogNorm_gaussian_sub_le {σ : ℝ≥0} (hσ : 0<σ) (s : Multiset ℂ) :
    (∫⁻ z, (s.map (fun r ↦ negativeLogNorm (z-r))).sum ∂circularGaussian σ) ≤
      (s.card : ℝ≥0∞)*gaussianNegativeLogBound σ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    have hX : Measurable (fun z : ℂ ↦ negativeLogNorm (z-x)) :=
      measurable_negativeLogNorm.comp (measurable_id.sub_const x)
    rw [lintegral_add_left hX,add_mul,one_mul]
    exact (add_le_add (lintegral_negativeLogNorm_gaussian_sub_le hσ x) ih).trans_eq (add_comm ..)

theorem lintegral_negativeLogNorm_polynomial_gaussian_le {σ : ℝ≥0} (hσ : 0<σ) (P : Polynomial ℂ) :
    (∫⁻ z, negativeLogNorm (P.eval z) ∂circularGaussian σ) ≤
      negativeLogNorm P.leadingCoeff+(P.natDegree : ℝ≥0∞)*gaussianNegativeLogBound σ := by
  have hSplit := IsAlgClosed.splits P
  have hEval (z : ℂ) : negativeLogNorm (P.eval z)≤
      negativeLogNorm P.leadingCoeff+(P.roots.map (fun r ↦ negativeLogNorm (z-r))).sum := by
    rw [hSplit.eval_eq_prod_roots]
    refine (negativeLogNorm_mul_le _ _).trans (add_le_add le_rfl ?_)
    simpa only [Multiset.map_map,Function.comp_def] using
      negativeLogNorm_multiset_prod_le (P.roots.map (fun r ↦ z-r))
  calc
    _ ≤ ∫⁻ z, negativeLogNorm P.leadingCoeff+(P.roots.map (fun r ↦ negativeLogNorm (z-r))).sum
        ∂circularGaussian σ := lintegral_mono hEval
    _ = negativeLogNorm P.leadingCoeff+
        (∫⁻ z, (P.roots.map (fun r ↦ negativeLogNorm (z-r))).sum ∂circularGaussian σ) := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    _ ≤ _ := add_le_add le_rfl ((lintegral_multiset_negativeLogNorm_gaussian_sub_le hσ P.roots).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast P.card_roots') zero_le))

end NHBandPoisson
