module

public import NHBandPoisson.GaussianLogNorm
public import NHBandPoisson.CompanionPoleIntegral
public import NHBandPoisson.RingVarianceProfile

/-! Gaussian negative logarithm bounds used for the derivative of the
row-resolvent quotient. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

private theorem circularGaussianDensity_le_of_half_le_norm {σ : ℝ≥0} (hσ : 0 < σ)
    {z : ℂ} (hz : 1/2 ≤ ‖z‖) :
    circularGaussianDensity σ z ≤ ENNReal.ofReal (4/Real.pi) := by
  rw [circularGaussianDensity_eq_radial hσ]
  apply ENNReal.ofReal_le_ofReal
  have hσR : 0 < (σ : ℝ) := NNReal.coe_pos.mpr hσ
  let t : ℝ := (8*(σ:ℝ))⁻¹
  have hT : 0 ≤ t := by dsimp [t]; positivity
  have hExp : Real.exp (-‖z‖^2/(2*(σ:ℝ))) ≤ Real.exp (-t) := by
    apply Real.exp_le_exp.mpr
    have hsq : (1/4:ℝ) ≤ ‖z‖^2 := by
      nlinarith [sq_nonneg (‖z‖-1/2)]
    have he : t = (1/4)/(2*(σ:ℝ)) := by unfold t; field_simp; norm_num
    have h' := div_le_div_of_nonneg_right (neg_le_neg hsq)
      (show 0 ≤ 2*(σ:ℝ) by positivity)
    simpa only [he, neg_div] using h'
  have hE : t * Real.exp (-t) ≤ 1 := by
    calc
      _ ≤ Real.exp t * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans
          (Real.add_one_le_exp t)) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    _ ≤ (2*Real.pi*(σ:ℝ))⁻¹ * Real.exp (-t) :=
      mul_le_mul_of_nonneg_left hExp (by positivity)
    _ = (4/Real.pi)*(t * Real.exp (-t)) := by
      unfold t
      field_simp [Real.pi_ne_zero]
      <;> ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq (mul_one _)

/-- The shifted derivative factor has uniformly bounded negative
logarithmic moment for every positive circular Gaussian variance. -/
theorem lintegral_negativeLogNorm_gaussian_sub_one_le {σ : ℝ≥0} (hσ : 0 < σ) :
    (∫⁻ z, negativeLogNorm (z-1) ∂circularGaussian σ) ≤ 5 := by
  let μ := circularGaussian σ
  let U : Set ℂ := ball 1 (1/2)
  let H (z : ℂ) := negativeLogNorm (z-1)
  have hH : Measurable H := measurable_negativeLogNorm.comp (measurable_id.sub_const _)
  have hfar : (∫⁻ z in Uᶜ, H z ∂μ) ≤ 1 := by
    have hZ (z : ℂ) (hz : z ∉ U) : H z ≤ 1 := by
      have hNorm : 1/2 ≤ ‖z-1‖ := by
        simpa only [U,mem_ball,dist_eq_norm,not_lt] using hz
      unfold H negativeLogNorm
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have hLog := Real.log_le_log (by norm_num : (0:ℝ)<1/2) hNorm
      rw [one_div, Real.log_inv] at hLog
      have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      linarith
    calc
      _ ≤ ∫⁻ _z in Uᶜ, (1:ℝ≥0∞) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (s := Uᶜ) measurableSet_ball.compl] with z hz using hZ z hz
      _ ≤ _ := by rw [setLIntegral_const,one_mul]; exact prob_le_one
  have hnear : (∫⁻ z in U, H z ∂μ) ≤ 4 := by
    unfold μ
    rw [circularGaussian_eq_withDensity hσ.ne',
      setLIntegral_withDensity_eq_setLIntegral_mul _
        (measurable_circularGaussianDensity σ) hH measurableSet_ball]
    have hInv : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖z-1‖⁻¹)) :=
      ((continuous_id.sub continuous_const).norm.measurable.inv).ennreal_ofReal
    calc
      _ ≤ ∫⁻ z in U, ENNReal.ofReal (4/Real.pi) * ENNReal.ofReal (‖z-1‖⁻¹) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (s := U) measurableSet_ball] with z hz
        have hDist : ‖z-1‖ < 1/2 := by simpa only [U,mem_ball,dist_eq_norm] using hz
        have hZ : 1/2 ≤ ‖z‖ := by
          have h := norm_sub_norm_le (1:ℂ) z
          rw [norm_one, norm_sub_rev] at h
          linarith
        have hUpper := negativeLogNorm_le_inversePower (z-1)
        have he : (‖z-1‖ ^ 2) ^ (-(1/2:ℝ)) = ‖z-1‖⁻¹ := by
          rw [← Real.rpow_natCast_mul (norm_nonneg _) 2,
            show ((2:ℕ):ℝ)*(-(1/2:ℝ)) = -1 by norm_num, Real.rpow_neg_one]
        rw [he] at hUpper
        change circularGaussianDensity σ z * H z ≤ _
        exact mul_le_mul (circularGaussianDensity_le_of_half_le_norm hσ hZ) hUpper zero_le zero_le
      _ = _ := by
        rw [lintegral_const_mul _ hInv]
        change ENNReal.ofReal (4/Real.pi) * (∫⁻ z in ball 1 (1/2:ℝ), ENNReal.ofReal (‖z-1‖⁻¹)) = _
        rw [lintegral_inv_dist_ball 1 (by norm_num : (0:ℝ)<1/2),
          ← ENNReal.ofReal_mul (by positivity),
          show (4/Real.pi)*(2*Real.pi*(1/2)) = 4 by field_simp [Real.pi_ne_zero]]
        norm_num
  change (∫⁻ z, H z ∂μ) ≤ _
  rw [← lintegral_add_compl H (show MeasurableSet U from measurableSet_ball)]
  exact (add_le_add hnear hfar).trans_eq (by norm_num)


/-- Centered Gaussian scaling isolates the negative logarithm of its
mean-square scale. -/
theorem lintegral_negativeLogNorm_centered_le {σ : ℝ≥0} (hσ : 0 < σ) :
    (∫⁻ z, negativeLogNorm z ∂circularGaussian σ) ≤
      3 + negativeLogNorm (Real.sqrt (2*(σ:ℝ)) : ℂ) := by
  let s := Real.sqrt (2*(σ:ℝ))
  let μ := circularGaussian (1/2)
  let f (z : ℂ) := (s:ℂ)*z
  have hs : 0 < s := by unfold s; positivity
  have hF : Measurable f := (continuous_const.mul continuous_id).measurable
  have hMap : μ.map f = circularGaussian σ := by
    rw [show μ = circularGaussian (1/2) from rfl, circularGaussian_map_real_mul]
    congr 1
    apply NNReal.eq
    change s^2*((1/2:ℝ≥0):ℝ) = (σ:ℝ)
    rw [show ((1/2:ℝ≥0):ℝ) = 1/2 from rfl, show s^2 = 2*(σ:ℝ) from Real.sq_sqrt (by positivity)]
    ring
  have hUnit : (∫⁻ z, negativeLogNorm z ∂μ) ≤ 3 := by
    have h := lintegral_negativeLogNorm_gaussian_sub_le (σ := (1/2:ℝ≥0)) (by norm_num) 0
    norm_num [μ,gaussianNegativeLogBound] at h ⊢
    exact h
  rw [← hMap,lintegral_map measurable_negativeLogNorm hF]
  calc
    _ ≤ ∫⁻ z, negativeLogNorm (s:ℂ) + negativeLogNorm z ∂μ :=
      lintegral_mono fun z ↦ negativeLogNorm_mul_le _ _
    _ = negativeLogNorm (s:ℂ) + ∫⁻ z, negativeLogNorm z ∂μ := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    _ ≤ _ := (add_le_add le_rfl hUnit).trans_eq (add_comm _ _)

/-- The bound is unchanged when the centered Gaussian variable is a
linear row action, including the zero action. -/
theorem lintegral_negativeLogNorm_gaussianRowAction_sub_one_le {J : Type*} [Fintype J]
    {σ : ℝ≥0} (hσ : 0 < σ) (a : J → ℂ) :
    (∫⁻ x, negativeLogNorm (gaussianRowAction a x-1)
      ∂Measure.pi (fun _ : J ↦ circularGaussian σ)) ≤ 5 := by
  by_cases ha : ∃ j, a j ≠ 0
  · have hF : Measurable (fun z : ℂ ↦ negativeLogNorm (z-1)) :=
      measurable_negativeLogNorm.comp (measurable_id.sub_const _)
    rw [← lintegral_map hF (continuous_gaussianRowAction a).measurable,
      map_gaussianRowAction_circularGaussian]
    exact lintegral_negativeLogNorm_gaussian_sub_one_le (gaussianRowActionVariance_pos hσ ha)
  · push Not at ha
    simp [gaussianRowAction,ha,negativeLogNorm]


theorem negativeLogNorm_le_of_norm_le {x y : ℂ} (hx : x ≠ 0) (hxy : ‖x‖≤‖y‖) :
    negativeLogNorm y ≤ negativeLogNorm x := by
  apply ENNReal.ofReal_le_ofReal
  exact neg_le_neg (Real.log_le_log (norm_pos_iff.mpr hx) hxy)

/-- Any nonzero coefficient of a Gaussian row action gives a lower
variance scale and thus an upper bound on its negative logarithm. -/
theorem lintegral_negativeLogNorm_gaussianRowAction_le_of_entry {J : Type*} [Fintype J]
    {σ : ℝ≥0} (hσ : 0<σ) (a : J → ℂ) (j : J) (hj : a j ≠ 0) :
    (∫⁻ x, negativeLogNorm (gaussianRowAction a x) ∂Measure.pi (fun _ : J ↦ circularGaussian σ)) ≤
      3 + negativeLogNorm ((Real.sqrt (2*(σ:ℝ)) : ℂ)*a j) := by
  let v := gaussianRowActionVariance σ a
  have hv : 0<v := gaussianRowActionVariance_pos hσ ⟨j,hj⟩
  have hCoeff : σ*‖a j‖₊^2 ≤ v :=
    Finset.single_le_sum (f := fun k ↦ σ*‖a k‖₊^2) (fun _ _ ↦ zero_le) (Finset.mem_univ j)
  have hCoeffR : (σ:ℝ)*‖a j‖^2 ≤ (v:ℝ) := by exact_mod_cast hCoeff
  have hs : 0<Real.sqrt (2*(σ:ℝ)) := by positivity
  have hScale : ‖(Real.sqrt (2*(σ:ℝ)) : ℂ)*a j‖ ≤ ‖(Real.sqrt (2*(v:ℝ)) : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [← Real.sqrt_sq (norm_nonneg (a j)), ← Real.sqrt_mul (by positivity : 0≤2*(σ:ℝ))]
    apply Real.sqrt_le_sqrt
    rwa [mul_assoc, mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)]
  rw [← lintegral_map measurable_negativeLogNorm (continuous_gaussianRowAction a).measurable,
    map_gaussianRowAction_circularGaussian]
  refine (lintegral_negativeLogNorm_centered_le hv).trans (add_le_add le_rfl
    (negativeLogNorm_le_of_norm_le (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') hj) hScale))

theorem negativeLogNorm_div_le (x y : ℂ) :
    negativeLogNorm (x/y) ≤ negativeLogNorm x + ENNReal.ofReal (Real.log ‖y‖) := by
  by_cases hx : x=0
  · simp [hx]
  by_cases hy : y=0
  · simp [hy]
  unfold negativeLogNorm
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy), neg_sub]
  exact (ENNReal.ofReal_add_le (p := Real.log ‖y‖) (q := -Real.log ‖x‖)).trans_eq (add_comm _ _)

end NHBandPoisson
