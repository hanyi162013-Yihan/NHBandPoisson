module

public import NHBandPoisson.ExponentialTiltSecondMoment
public import NHBandPoisson.CenteredExponentialWeight

/-! A second exponential moment bounds the mass of any event under a
normalized tilt in terms of its mass under the reference law. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem measureReal_tilted_le_sqrt_of_centered_exp_secondMoment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f)
    {M J : ℝ} (hM : ∀ x, |f x| ≤ M)
    (hSecond : (∫ x, Real.exp (2 * (f x - ∫ y, f y ∂μ)) ∂μ) ≤ J)
    {A : Set X} (hA : MeasurableSet A) :
    (μ.tilted f).real A ≤ Real.sqrt J * Real.sqrt (μ.real A) := by
  let m := ∫ y, f y ∂μ
  let F (x : X) := f x - m
  let E (x : X) := Real.exp (F x)
  let Z := ∫ x, E x ∂μ
  let d (x : X) := E x / Z
  let iA := A.indicator (fun _ : X ↦ (1 : ℝ))
  have hF : Measurable F := hf.sub_const m
  have hFB (x : X) : |F x| ≤ M + |m| := (abs_sub _ _).trans (add_le_add (hM x) le_rfl)
  have hZ : 1 ≤ Z := one_le_integral_exp_centered_of_bounded μ hf hM
  have hZp : 0 < Z := zero_lt_one.trans_le hZ
  have hd (x : X) : 0 ≤ d x := div_nonneg (Real.exp_pos _).le hZp.le
  have hI : Integrable d μ := (integrable_exp_of_measurable_abs_le hF hFB).div_const _
  have hD (x : X) : (d x) ^ 2 = Real.exp (2 * F x) / Z ^ 2 := by
    unfold d E
    rw [div_pow, ← Real.exp_nat_mul]
    rfl
  have hInt : Integrable (fun x ↦ (d x) ^ 2) μ := by
    simp_rw [hD]
    exact (integrable_exp_of_measurable_abs_le (hF.const_mul (2 : ℝ)) (fun x ↦ by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hFB x) (by norm_num))).div_const _
  have hLp : MemLp d 2 μ := (memLp_two_iff_integrable_sq hI.aestronglyMeasurable).mpr hInt
  have hIA : MemLp iA 2 μ := (memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet
  have hSq : (∫ x, (d x) ^ 2 ∂μ) ≤ J := by
    simp_rw [hD, integral_div]
    exact (div_le_self (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (one_le_pow₀ hZ)).trans hSecond
  have hAsq : ∫ x, (iA x) ^ 2 ∂μ = μ.real A := by
    have hI : (fun x ↦ (iA x) ^ 2) = iA := by
      funext x
      by_cases hx : x ∈ A <;> simp [iA, hx]
    rw [hI]
    unfold iA
    rw [integral_indicator hA, setIntegral_const]
    simp
  have hTilt : μ.tilted f = μ.withDensity (fun x ↦ ENNReal.ofReal (d x)) := by
    rw [← tilt_sub_const_eq μ f m]
    rfl
  have hDMeas : Measurable d := hF.exp.div_const _
  have he : (μ.tilted f).real A = ∫ x, ‖d x‖ * ‖iA x‖ ∂μ := by
    calc
      _ = ∫ x in A, (1 : ℝ) ∂μ.tilted f := by rw [setIntegral_const]; simp
      _ = ∫ x in A, d x ∂μ := by
        rw [hTilt, setIntegral_withDensity_eq_setIntegral_toReal_smul hDMeas.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ hA]
        simp only [ENNReal.toReal_ofReal (hd _), smul_eq_mul, mul_one]
      _ = _ := by
        rw [← integral_indicator hA]
        apply integral_congr_ae
        exact ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ A <;> simp [iA, hx, Real.norm_of_nonneg (hd x)]
  rw [he]
  refine (integral_mul_norm_le_sqrt_integral_sq hLp hIA).trans ?_
  rw [hAsq]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hSq) (Real.sqrt_nonneg _)

end NHBandPoisson
