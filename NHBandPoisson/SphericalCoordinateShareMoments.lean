module

public import NHBandPoisson.EigenlineBlockDirectionLaw
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The exact second moment of a squared coordinate of a uniform
complex unit direction gives its mean site participation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Interval

namespace NHBandPoisson

theorem squaredDirectionShares_normalizedGaussianDirection {I : Type*} [Fintype I] (x : I → ℂ) (j : I) :
    squaredDirectionShares (normalizedGaussianDirection x) j = ‖x j‖ ^ 2 / directionLengthSq x := by
  unfold squaredDirectionShares normalizedGaussianDirection
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (directionLengthSq_nonneg x), div_eq_inv_mul]

theorem sphericalCoordinateShareLaw_tail {n : ℕ} (j : Fin (n + 1)) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    sphericalCoordinateShareLaw (n + 1) {u | t < u j} = ENNReal.ofReal ((1 - t) ^ n) := by
  let F (x : Fin (n + 1) → ℂ) := squaredDirectionShares (normalizedGaussianDirection x)
  have hF : Measurable F := measurable_squaredDirectionShares.comp measurable_normalizedGaussianDirection
  have hE : MeasurableSet {u : Fin (n + 1) → ℝ | t < u j} :=
    measurableSet_lt measurable_const (measurable_pi_apply j)
  rw [sphericalCoordinateShareLaw, kernelSphereLaw,
    Measure.map_map measurable_squaredDirectionShares measurable_normalizedGaussianDirection]
  change ((Measure.pi (fun _ : Fin (n + 1) ↦ circularGaussian (1 / 2))).map F) _ = _
  rw [Measure.map_apply hF hE]
  have hPre : F ⁻¹' {u | t < u j} = {x | t * directionLengthSq x < ‖x j‖ ^ 2} := by
    ext x
    change t < squaredDirectionShares (normalizedGaussianDirection x) j ↔ t * directionLengthSq x < _
    rw [squaredDirectionShares_normalizedGaussianDirection]
    rcases (directionLengthSq_nonneg x).eq_or_lt with h | h
    · have hx := (directionLengthSq_eq_zero_iff x).mp h.symm
      simp [hx, not_lt_of_ge ht, directionLengthSq]
    · rw [lt_div_iff₀ h]
  change (Measure.pi (fun _ : Fin (n + 1) ↦ circularGaussian (1 / 2))) (F ⁻¹' {u | t < u j}) = _
  rw [hPre]
  exact circularGaussianPi_coordinate_share j (σ := 1 / 2) (by norm_num) ht ht'

theorem ae_sphericalCoordinateShareLaw_mem_unitInterval {W : ℕ} (j : Fin W) :
    ∀ᵐ x ∂sphericalCoordinateShareLaw W, x j ∈ Icc (0 : ℝ) 1 := by
  have : Nonempty (Fin W) := ⟨j⟩
  apply (ae_map_iff measurable_squaredDirectionShares.aemeasurable
    ((measurable_pi_apply j) measurableSet_Icc)).mpr
  filter_upwards [ae_kernelSphereLaw_length_eq_one (I := Fin W)] with v hv
  refine ⟨sq_nonneg _, ?_⟩
  have hLe : ‖v j‖ ^ 2 ≤ directionLengthSq v :=
    Finset.single_le_sum (f := fun i ↦ ‖v i‖ ^ 2) (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
  exact hLe.trans_eq hv

theorem sphericalCoordinateShareLaw_tail_zero_of_one_le {W : ℕ} (j : Fin W) {t : ℝ} (ht : 1 ≤ t) :
    sphericalCoordinateShareLaw W {u | t < u j} = 0 := by
  have h : ∀ᵐ x ∂sphericalCoordinateShareLaw W, ¬ t < x j :=
    (ae_sphericalCoordinateShareLaw_mem_unitInterval j).mono fun x hx ↦ not_lt_of_ge (hx.2.trans ht)
  simpa only [not_not] using ae_iff.mp h

private theorem integral_sub_pow (n : ℕ) :
    (∫ t in (0 : ℝ)..1, (1 - t) ^ n) = (1 : ℝ) / (n + 1) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) (fun x : ℝ ↦ x ^ n) 1
  simp only [sub_self, sub_zero] at h
  rw [h, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]

private theorem integral_spherical_second_moment_density (n : ℕ) :
    (∫ t in (0 : ℝ)..1, (1 - t) ^ n * (2 * t)) = (2 : ℝ) / ((n + 1) * (n + 2)) := by
  have hEq (t : ℝ) : (1 - t) ^ n * (2 * t) = 2 * ((1 - t) ^ n - (1 - t) ^ (n + 1)) := by
    rw [pow_succ]
    ring
  simp_rw [hEq]
  have hC (m : ℕ) : Continuous (fun t : ℝ ↦ (1 - t) ^ m) := (continuous_const.sub continuous_id).pow m
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((hC n).intervalIntegrable 0 1) ((hC (n + 1)).intervalIntegrable 0 1),
    integral_sub_pow, integral_sub_pow]
  push_cast
  field_simp
  <;> ring

theorem lintegral_sphericalCoordinateShareLaw_sq {n : ℕ} (j : Fin (n + 1)) :
    (∫⁻ u, ENNReal.ofReal ((u j) ^ 2) ∂sphericalCoordinateShareLaw (n + 1)) =
      ENNReal.ofReal ((2 : ℝ) / ((n + 1) * (n + 2))) := by
  let μ := sphericalCoordinateShareLaw (n + 1)
  let f (u : Fin (n + 1) → ℝ) := u j
  let P (t : ℝ) := μ {u | t < f u} * ENNReal.ofReal (2 * t)
  have hF : Measurable f := measurable_pi_apply j
  have hNN : 0 ≤ᵐ[μ] f := (ae_sphericalCoordinateShareLaw_mem_unitInterval j).mono fun _ h ↦ h.1
  have hG : Continuous (fun t : ℝ ↦ 2 * t) := continuous_const.mul continuous_id
  have hGN : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ (2 * t : ℝ) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ mul_nonneg (by norm_num) ht.le
  have hCake := lintegral_comp_eq_lintegral_meas_lt_mul μ hNN hF.aemeasurable
    (fun t _ ↦ hG.intervalIntegrable 0 t) hGN
  have hAnti (t : ℝ) : (∫ x in 0..t, 2 * x) = t ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  simp_rw [hAnti] at hCake
  change (∫⁻ u, ENNReal.ofReal (f u ^ 2) ∂μ) = _
  rw [hCake]
  change (∫⁻ t in Ioi 0, P t) = _
  have hI : Ioo (0 : ℝ) 1 ⊆ Ioi 0 := fun _ ht ↦ ht.1
  have hRestr : (∫⁻ t in Ioi 0, P t) = ∫⁻ t in Ioo 0 1, P t := by
    have hEq : P =ᵐ[volume.restrict (Ioi 0)] (Ioo 0 1).indicator P := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      by_cases h : t ∈ Ioo 0 1
      · rw [indicator_of_mem h]
      · have h₁ : 1 ≤ t := le_of_not_gt fun ht' ↦ h ⟨ht, ht'⟩
        rw [indicator_of_notMem h]
        change μ {u | t < f u} * ENNReal.ofReal (2 * t) = 0
        rw [show μ {u | t < f u} = 0 from sphericalCoordinateShareLaw_tail_zero_of_one_le j h₁, zero_mul]
    rw [lintegral_congr_ae hEq, lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr hI]
  rw [hRestr]
  let g (t : ℝ) := (1 - t) ^ n * (2 * t)
  have hEq : P =ᵐ[volume.restrict (Ioo 0 1)] fun t ↦ ENNReal.ofReal (g t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    change sphericalCoordinateShareLaw (n + 1) {u | t < u j} * ENNReal.ofReal (2 * t) = _
    rw [sphericalCoordinateShareLaw_tail j ht.1.le ht.2, ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr ht.2.le) _)]
  have hC : Continuous g := ((continuous_const.sub continuous_id).pow n).mul hG
  rw [lintegral_congr_ae hEq, restrict_Ioo_eq_restrict_Ioc]
  have hgI : Integrable g (volume.restrict (Ioc 0 1)) := (hC.intervalIntegrable 0 1).1
  have hg₀ : 0 ≤ᵐ[volume.restrict (Ioc 0 1)] g :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦
      mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (mul_nonneg (by norm_num) ht.1.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hgI hg₀, ← intervalIntegral.integral_of_le zero_le_one]
  exact congrArg ENNReal.ofReal (integral_spherical_second_moment_density n)

end NHBandPoisson
