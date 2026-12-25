module

public import NHBandPoisson.ExponentialTiltEventBound

/-! A uniformly bounded centered second moment for one factor and a
centered second moment approaching one for another give stability of
the normalized tilt in total variation. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem tvDist_tilted_le_two_integral_abs_exp_sub_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f)
    (hI : Integrable (fun x ↦ Real.exp (f x)) μ) :
    tvDist (μ.tilted f) μ ≤ 2 * ∫ x, |Real.exp (f x) - 1| ∂μ := by
  let F (x : X) := Real.exp (f x)
  let Z := ∫ x, F x ∂μ
  let d (x : X) := F x / Z
  let : NeZero μ := ⟨IsProbabilityMeasure.ne_zero μ⟩
  have hZ : 0 < Z := integral_exp_pos hI
  have hd (x : X) : 0 ≤ d x := div_nonneg (Real.exp_pos _).le hZ.le
  have hD : Integrable d μ := hI.div_const Z
  have hDE : Integrable (fun x ↦ ENNReal.ofReal (d x)) μ :=
    ⟨(hf.exp.div_const Z).ennreal_ofReal.aestronglyMeasurable, by
      change (∫⁻ x, ‖ENNReal.ofReal (d x)‖ₑ ∂μ) < ∞
      simpa only [enorm_eq_self] using hD.lintegral_lt_top⟩
  have h₁ : Integrable (fun x ↦ |F x - 1|) μ := (hI.sub (integrable_const _)).norm
  have h₂ : Integrable (fun x ↦ |d x - F x|) μ := (hD.sub hI).norm
  have hLeft : tvDist (μ.tilted f) μ = ∫ x, |d x - 1| ∂μ := by
    rw [show μ.tilted f = μ.withDensity (fun x ↦ ENNReal.ofReal (d x)) from rfl,
      tvDist_withDensity_self_eq_integral hDE]
    simp only [ENNReal.toReal_ofReal (hd _), abs_sub_comm (1 : ℝ)]
  have hInt : (∫ x, |d x - F x| ∂μ) = |1 - Z| := by
    have he (x : X) : |d x - F x| = |Z⁻¹ - 1| * F x := by
      unfold d
      rw [show F x / Z - F x = (Z⁻¹ - 1) * F x by ring,
        abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    simp_rw [he, integral_const_mul]
    change |Z⁻¹ - 1| * Z = _
    calc
      _ = |Z⁻¹ - 1| * |Z| := by rw [abs_of_pos hZ]
      _ = |(Z⁻¹ - 1) * Z| := (abs_mul _ _).symm
      _ = _ := by rw [show (Z⁻¹ - 1) * Z = 1 - Z by field_simp [hZ.ne']]
  have hZdiff : |1 - Z| ≤ ∫ x, |F x - 1| ∂μ := by
    have h := norm_integral_le_integral_norm (μ := μ) (fun x ↦ F x - 1)
    have he : (∫ x, F x - 1 ∂μ) = Z - 1 := by
      rw [integral_sub hI (integrable_const _), integral_const, probReal_univ, one_smul]
    simpa only [Real.norm_eq_abs, he, abs_sub_comm Z 1] using h
  rw [hLeft]
  have hLe := integral_mono ((hD.sub (integrable_const _)).norm) (h₂.add h₁)
    (fun x ↦ by
      change |d x - 1| ≤ |d x - F x| + |F x - 1|
      exact abs_sub_le _ _ _)
  change (∫ x, |d x - 1| ∂μ) ≤ ∫ x, |d x - F x| + |F x - 1| ∂μ at hLe
  rw [integral_add h₂ h₁, hInt] at hLe
  linarith only [hLe, hZdiff]

theorem tvDist_tilted_add_le_of_centered_exp_secondMoments {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M N J K : ℝ} (hM : ∀ x, |f x| ≤ M) (hN : ∀ x, |g x| ≤ N)
    (hJ : (∫ x, Real.exp (2 * (f x - ∫ y, f y ∂μ)) ∂μ) ≤ J)
    (hK : (∫ x, Real.exp (2 * (g x - ∫ y, g y ∂μ)) ∂μ) ≤ K) :
    tvDist (μ.tilted (f + g)) (μ.tilted f) ≤ 2 * Real.sqrt J * Real.sqrt (K - 1) := by
  let mf := ∫ y, f y ∂μ
  let mg := ∫ y, g y ∂μ
  let F (x : X) := f x - mf
  let G (x : X) := g x - mg
  let E (x : X) := Real.exp (F x)
  let Z := ∫ x, E x ∂μ
  let R := μ.tilted F
  have hF : Measurable F := hf.sub_const mf
  have hG : Measurable G := hg.sub_const mg
  have hFB (x : X) : |F x| ≤ M + |mf| := (abs_sub _ _).trans (add_le_add (hM x) le_rfl)
  have hGB (x : X) : |G x| ≤ N + |mg| := (abs_sub _ _).trans (add_le_add (hN x) le_rfl)
  have hEI : Integrable E μ := integrable_exp_of_measurable_abs_le hF hFB
  let : IsProbabilityMeasure R := isProbabilityMeasure_tilted hEI
  have hEG : Integrable (fun x ↦ Real.exp (G x)) R := integrable_exp_of_measurable_abs_le hG hGB
  have hZ : 1 ≤ Z := one_le_integral_exp_centered_of_bounded μ hf hM
  have hE₂ : Integrable (fun x ↦ E x ^ 2) μ := by
    simp only [E, ← Real.exp_nat_mul, Nat.cast_ofNat]
    exact integrable_exp_of_measurable_abs_le (M := 2 * (M + |mf|)) (hF.const_mul (2 : ℝ)) fun x ↦ by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hFB x) (by norm_num)
  have hCenter := integral_abs_exp_centered_sub_one_mul_le μ hg hN hK hF.exp
    (fun _ ↦ (Real.exp_pos _).le) hE₂
  have hRR : R.tilted G = μ.tilted (f + g) := by
    rw [tilted_tilted hEI]
    have he : F + G = fun x ↦ (f + g) x - (mf + mg) := by
      funext x
      unfold F G
      simp only [Pi.add_apply]
      ring
    rw [he, tilt_sub_const_eq]
  have hRf : R = μ.tilted f := tilt_sub_const_eq μ f mf
  have hE (x : X) : 0 ≤ |Real.exp (G x) - 1| * E x := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hBound : (∫ x, |Real.exp (G x) - 1| ∂R) ≤ Real.sqrt J * Real.sqrt (K - 1) := by
    trans ∫ x, |Real.exp (G x) - 1| * E x ∂μ
    · change (∫ x, |Real.exp (G x) - 1| ∂μ.tilted F) ≤ _
      rw [integral_tilted]
      simp only [smul_eq_mul]
      have he (x : X) : Real.exp (F x) / (∫ y, Real.exp (F y) ∂μ) * |Real.exp (G x) - 1| =
          (|Real.exp (G x) - 1| * E x) / Z := by unfold E Z; ring
      simp_rw [he, integral_div]
      exact div_le_self (integral_nonneg hE) hZ
    · exact hCenter.2.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
        simpa only [E, ← Real.exp_nat_mul, Nat.cast_ofNat] using hJ)) (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))
  rw [← hRR, ← hRf]
  exact (tvDist_tilted_le_two_integral_abs_exp_sub_one R hG hEG).trans
    ((mul_le_mul_of_nonneg_left hBound (by norm_num)).trans_eq (by ring))

end NHBandPoisson
