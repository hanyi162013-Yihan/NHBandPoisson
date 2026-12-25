module

public import NHBandPoisson.CosineDropIntegral
public import NHBandPoisson.CosineSpectrumMomentBounds

/-! Cutting the positive lag integral at a small and a large
spacing changes each frequency's exact weighted integral by a controlled amount. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

theorem integrableOn_and_integral_inv_sq_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ (t^2)⁻¹) (Ioi r) ∧
      (∫ t : ℝ in Ioi r, (t^2)⁻¹) = r⁻¹ := by
  have he (t : ℝ) (ht : t ∈ Ioi r) : t^(-2:ℝ) = (t^2)⁻¹ := by
    rw [Real.rpow_neg (hr.trans ht).le,Real.rpow_two]
  refine ⟨(integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hr).congr_fun he measurableSet_Ioi,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he,
    integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hr]
  norm_num [Real.rpow_neg_one]

def cosineFrequencyKernel (j : ℤ) (t : ℝ) : ℝ := cosineFrequencyDrop j t/t^2

theorem cosineFrequencyKernel_nonneg (j : ℤ) (t : ℝ) : 0 ≤ cosineFrequencyKernel j t :=
  div_nonneg (cosineFrequencyDrop_nonneg j t) (sq_nonneg _)

theorem integrableOn_and_integral_cosineFrequencyKernel (j : ℤ) :
    IntegrableOn (cosineFrequencyKernel j) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), cosineFrequencyKernel j t) = Real.pi^2*|(j:ℝ)| := by
  obtain ⟨hI,h⟩ := integrableOn_and_integral_cosineDrop_div_sq_Ioi (2*Real.pi*(j:ℝ))
  refine ⟨hI,h.trans ?_⟩
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_pos Real.pi_pos]
  ring

theorem integral_cosineFrequencyKernel_Ioi_le (j : ℤ) {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi r, cosineFrequencyKernel j t) ≤ 2/r := by
  have hI := (integrableOn_and_integral_cosineFrequencyKernel j).1.mono_set
    (Ioi_subset_Ioi hr.le)
  obtain ⟨hE,hV⟩ := integrableOn_and_integral_inv_sq_Ioi hr
  calc
    _ ≤ ∫ t in Ioi r, 2*(t^2)⁻¹ := by
      refine setIntegral_mono_on hI (hE.const_mul 2) measurableSet_Ioi (fun t ht ↦ ?_)
      unfold cosineFrequencyKernel
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (cosineFrequencyDrop_le_two j t) (by positivity)
    _ = _ := by rw [integral_const_mul,hV,div_eq_mul_inv]

theorem integral_cosineFrequencyKernel_near_zero_le (j : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ t in (0:ℝ)..r, cosineFrequencyKernel j t) ≤ 2*Real.pi^2*(j:ℝ)^2*r := by
  have hI := (integrableOn_and_integral_cosineFrequencyKernel j).1
  rw [intervalIntegral.integral_of_le hr]
  calc
    _ ≤ ∫ _ in Ioc (0:ℝ) r, 2*Real.pi^2*(j:ℝ)^2 := by
      refine setIntegral_mono_on (hI.mono_set Ioc_subset_Ioi_self)
        (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc (fun t ht ↦ ?_)
      unfold cosineFrequencyKernel cosineFrequencyDrop
      apply (div_le_iff₀ (sq_pos_of_pos ht.1)).mpr
      have h := Real.one_sub_sq_div_two_le_cos (x := 2*Real.pi*(j:ℝ)*t)
      nlinarith only [h]
    _ = _ := by
      rw [setIntegral_const, measureReal_def,Real.volume_Ioc,sub_zero,
        ENNReal.toReal_ofReal hr,smul_eq_mul,mul_comm]

theorem cosineFrequencyKernel_cutoff_bounds (j : ℤ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    let I := ∫ t in r..1, cosineFrequencyKernel j t
    0 ≤ I ∧ I ≤ 2/r ∧ I ≤ Real.pi^2*|(j:ℝ)| ∧
      Real.pi^2*|(j:ℝ)|-I ≤ 2*Real.pi^2*(j:ℝ)^2*r+2 := by
  intro I
  obtain ⟨hI,hWhole⟩ := integrableOn_and_integral_cosineFrequencyKernel j
  have hIr := hI.mono_set (Ioi_subset_Ioi hr.le)
  have hI₁ := hI.mono_set (Ioi_subset_Ioi zero_le_one)
  have hLeft := intervalIntegral.integral_interval_add_Ioi hI hIr
  have hRight := intervalIntegral.integral_interval_add_Ioi hIr hI₁
  have hPos₁ : 0 ≤ (∫ t in Ioi (1:ℝ), cosineFrequencyKernel j t) :=
    integral_nonneg (cosineFrequencyKernel_nonneg j)
  have hPos₀ : 0 ≤ (∫ t in (0:ℝ)..r, cosineFrequencyKernel j t) :=
    intervalIntegral.integral_nonneg hr.le (fun t _ ↦ cosineFrequencyKernel_nonneg j t)
  have hUpper₁ : (∫ t in Ioi (1:ℝ), cosineFrequencyKernel j t) ≤ 2 := by
    simpa only [div_one] using integral_cosineFrequencyKernel_Ioi_le j zero_lt_one
  have hUpper₀ := integral_cosineFrequencyKernel_near_zero_le j hr.le
  have hUpperR := integral_cosineFrequencyKernel_Ioi_le j hr
  rw [hWhole] at hLeft
  change I+(∫ t in Ioi (1:ℝ), cosineFrequencyKernel j t) =
    ∫ t in Ioi r, cosineFrequencyKernel j t at hRight
  refine ⟨intervalIntegral.integral_nonneg hr' (fun t _ ↦ cosineFrequencyKernel_nonneg j t),
    by linarith only [hRight,hPos₁,hUpperR],
    by linarith only [hLeft,hRight,hPos₀,hPos₁],?_⟩
  linarith only [hLeft,hRight,hUpper₀,hUpper₁]

end NHBandPoisson
