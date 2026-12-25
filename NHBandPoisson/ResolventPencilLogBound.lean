module

public import NHBandPoisson.PinnedPencilDerivative
public import NHBandPoisson.PencilGaussianLogMoments

/-! The negative logarithmic bound for the derivative, conditional on
the exterior of the two Gaussian rows. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ} {J : Type*} [Fintype J]

theorem ae_gaussianRowAction_ne_of_coefficient {σ : ℝ≥0} (hσ : 0<σ)
    (a : J → ℂ) (ha : ∃ j, a j ≠ 0) (z : ℂ) :
    ∀ᵐ x ∂Measure.pi (fun _ : J ↦ circularGaussian σ), gaussianRowAction a x ≠ z := by
  let μ := Measure.pi (fun _ : J ↦ circularGaussian σ)
  let v := gaussianRowActionVariance σ a
  have hv : 0<v := gaussianRowActionVariance_pos hσ ha
  have h : ∀ᵐ x : ℂ ∂circularGaussian v, x ≠ z := by
    rw [circularGaussian_eq_withDensity hv.ne']
    have hVol : ∀ᵐ x : ℂ ∂volume, x ≠ z := by rw [ae_iff]; simp
    exact (withDensity_absolutelyContinuous _ _).ae_le hVol
  have hMap : μ.map (gaussianRowAction a) = circularGaussian v :=
    map_gaussianRowAction_circularGaussian σ a
  exact (ae_map_iff (continuous_gaussianRowAction a).measurable.aemeasurable
    (measurableSet_singleton z).compl).mp (hMap ▸ h)

private theorem ae_gaussianRowAction_ne_one {σ : ℝ≥0} (hσ : 0<σ) (a : J → ℂ) :
    ∀ᵐ x ∂Measure.pi (fun _ : J ↦ circularGaussian σ), gaussianRowAction a x ≠ 1 := by
  by_cases ha : ∃ j, a j ≠ 0
  · exact ae_gaussianRowAction_ne_of_coefficient hσ a ha 1
  · push Not at ha
    filter_upwards with x
    simp [gaussianRowAction,ha]

set_option maxHeartbeats 1200000 in
/-- The denominator in the quotient rule accounts for the positive
logarithm of the physical row residual. The remaining negative logarithm
is bounded uniformly in the exterior, with only the explicit row scale. -/
theorem lintegral_negativeLogNorm_resolventPencil_deriv_le {σ : ℝ≥0} (hσ : 0<σ)
    (A : BandMatrix W ℓ) (i : Site W ℓ) (e : J ↪ Site W ℓ) (j : J) (hj : e j=i)
    (z : ℂ) (hA : ∀ k, A i k=0)
    (hz : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0) :
    let μ := Measure.pi (fun _ : J ↦ circularGaussian σ)
    (∫⁻ x, ∫⁻ y, negativeLogNorm
      (deriv (rowResolventQuotient (addGaussianRow A i e x) i (embeddedGaussianRow e y)) z) ∂μ ∂μ) ≤
      8 + negativeLogNorm (Real.sqrt (2*(σ:ℝ)) : ℂ) +
        2 * ∫⁻ x, ENNReal.ofReal (Real.log ‖gaussianRowAction (pinnedPencilCoefficients A i e z) x-z‖) ∂μ := by
  intro μ
  let a := pinnedPencilCoefficients A i e z
  let aD := pinnedPencilCoefficientDerivatives A i e z
  let f (x : J → ℂ) := gaussianRowAction a x-z
  let fD (x : J → ℂ) := gaussianRowAction aD x-1
  let c := negativeLogNorm (Real.sqrt (2*(σ:ℝ)) : ℂ)
  let B (x : J → ℂ) := ENNReal.ofReal (Real.log ‖f x‖)
  let M (x : J → ℂ) := negativeLogNorm (fD x)
  have ha : a j = 1 := by simp [a,pinnedPencilCoefficients,hj]
  have hF : ∀ᵐ x ∂μ, f x ≠ 0 := by
    filter_upwards [ae_gaussianRowAction_ne_of_coefficient hσ a ⟨j,by simp [ha]⟩ z]
      with x hx
    exact sub_ne_zero.mpr hx
  have hFD : ∀ᵐ x ∂μ, fD x ≠ 0 := by
    filter_upwards [ae_gaussianRowAction_ne_one hσ aD] with x hx
    exact sub_ne_zero.mpr hx
  have hB : Measurable B := ENNReal.measurable_ofReal.comp
    (Real.measurable_log.comp ((continuous_gaussianRowAction a).sub continuous_const).norm.measurable)
  have hM : Measurable M := measurable_negativeLogNorm.comp
    ((continuous_gaussianRowAction aD).sub continuous_const).measurable
  have hL :
      (∫⁻ x, ∫⁻ y, negativeLogNorm
        (deriv (rowResolventQuotient (addGaussianRow A i e x) i (embeddedGaussianRow e y)) z) ∂μ ∂μ) ≤
      ∫⁻ x, (3+c+M x)+2*B x ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [hF,hFD] with x hx hxD
    let d := pinnedPencilDerivativeCoefficients A i e x z
    have hd : d j = -fD x := pinnedPencilDerivativeCoefficients_at_pin A i e x z j hj
    have hd0 : d j ≠ 0 := by rw [hd]; exact neg_ne_zero.mpr hxD
    have hLog y :
        negativeLogNorm (deriv (rowResolventQuotient (addGaussianRow A i e x) i
          (embeddedGaussianRow e y)) z) ≤ negativeLogNorm (gaussianRowAction d y) + 2*B x := by
      rw [(hasDerivAt_rowResolventQuotient_pinnedPencilAction A i e x y z hA hz hx).deriv]
      refine (negativeLogNorm_div_le _ _).trans_eq ?_
      change _ + ENNReal.ofReal (Real.log ‖f x^2‖) = _ + _
      rw [norm_pow, Real.log_pow]
      push_cast
      rw [ENNReal.ofReal_mul (show (0:ℝ)≤2 by norm_num), ENNReal.ofReal_ofNat]
    calc
      _ ≤ ∫⁻ y, negativeLogNorm (gaussianRowAction d y) + 2*B x ∂μ :=
        lintegral_mono hLog
      _ = (∫⁻ y, negativeLogNorm (gaussianRowAction d y) ∂μ) + 2*B x := by
        have hg : Measurable (fun y ↦ negativeLogNorm (gaussianRowAction d y)) :=
          measurable_negativeLogNorm.comp (continuous_gaussianRowAction d).measurable
        rw [lintegral_add_left hg,lintegral_const,measure_univ,mul_one]
      _ ≤ _ := by
        apply add_le_add _ le_rfl
        refine (lintegral_negativeLogNorm_gaussianRowAction_le_of_entry hσ d j hd0).trans ?_
        rw [add_assoc]
        apply add_le_add le_rfl
        exact (negativeLogNorm_mul_le _ _).trans_eq (by
          rw [hd]
          change c + negativeLogNorm (-(fD x)) = c + M x
          simp [negativeLogNorm,M])
  refine hL.trans ?_
  have hM' : Measurable (fun x ↦ 3+c+M x) := measurable_const.add hM
  rw [lintegral_add_left hM', lintegral_add_left measurable_const, lintegral_const, measure_univ,
    mul_one, lintegral_const_mul _ hB]
  apply add_le_add _ le_rfl
  have hMbound : (∫⁻ x, M x ∂μ) ≤ 5 :=
    lintegral_negativeLogNorm_gaussianRowAction_sub_one_le hσ aD
  calc
    _ ≤ 3+c+5 := add_le_add le_rfl hMbound
    _ = _ := by
      change 3+c+5=(8:ℝ≥0∞)+c
      rw [add_right_comm]
      norm_num

end NHBandPoisson
