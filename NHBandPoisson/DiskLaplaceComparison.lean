module

public import NHBandPoisson.DiskSmoothedLaplaceTest
public import NHBandPoisson.PoissonProduct
public import Mathlib.MeasureTheory.Integral.Prod

/-! A disk count comparison controls the Laplace functional of finite
point configurations coupled on one probability space. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

theorem configurationDiskCount_nonneg {J : Type*} [Fintype J]
    (w : J → ℂ) (z : ℂ) (r : ℝ) : 0 ≤ configurationDiskCount w z r := by
  unfold configurationDiskCount
  apply Finset.sum_nonneg
  intro j _
  by_cases hj : w j ∈ ball z r <;> simp [hj]

theorem configurationDiskCount_le_card {J : Type*} [Fintype J]
    (w : J → ℂ) (z : ℂ) (r : ℝ) : configurationDiskCount w z r ≤ Fintype.card J := by
  unfold configurationDiskCount
  calc
    _ ≤ ∑ _ : J, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : w j ∈ ball z r <;> simp [hj]
    _ = _ := by simp

theorem measurable_configurationDiskCount_joint {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (X : Ω → J → ℂ) (hX : Measurable X) (r : ℝ) :
    Measurable (fun p : Ω × ℂ ↦ configurationDiskCount (X p.1) p.2 r) := by
  unfold configurationDiskCount
  apply Finset.measurable_fun_sum
  intro j _
  have hA : Measurable (fun p : Ω × ℂ ↦ dist (X p.1 j) p.2) :=
    ((measurable_pi_apply j).comp (hX.comp measurable_fst)).dist measurable_snd
  let V := {p : Ω × ℂ | dist (X p.1 j) p.2 < r}
  have hV : MeasurableSet V := measurableSet_lt hA measurable_const
  have he : (fun p : Ω × ℂ ↦ (ball p.2 r).indicator (fun _ ↦ (1:ℝ)) (X p.1 j)) =
      V.indicator (fun _ ↦ (1:ℝ)) := by
    funext p
    rfl
  rw [he]
  exact measurable_const.indicator hV

theorem measurable_configurationDiskCount {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (X : Ω → J → ℂ) (hX : Measurable X) (z : ℂ) (r : ℝ) :
    Measurable (fun p ↦ configurationDiskCount (X p) z r) := by
  change Measurable ((fun p : Ω × ℂ ↦ configurationDiskCount (X p.1) p.2 r) ∘
    (fun p : Ω ↦ (p,z)))
  exact (measurable_configurationDiskCount_joint X hX r).comp
    (measurable_id.prodMk measurable_const)

theorem abs_sum_test_sub_diskSmoothed_le {J : Type*} [Fintype J]
    (w : J → ℂ) (f : ℂ → ℝ) {R r ε : ℝ} (hr : 0 < r)
    (hF : ∀ z, R < ‖z‖ → f z = 0)
    (hApprox : ∀ z, |diskSmoothedTest f r z - f z| ≤ ε) :
    |(∑ j, f (w j)) - (∑ j, diskSmoothedTest f r (w j))| ≤
      ε * configurationDiskCount w 0 (R+r) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [configurationDiskCount, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : w j ∈ ball (0:ℂ) (R+r)
  · rw [indicator_of_mem hj, mul_one, abs_sub_comm]
    exact hApprox (w j)
  · have hRad : R+r ≤ ‖w j‖ := by
      simpa only [mem_ball,dist_zero_right,not_lt] using hj
    have hRad' : R < ‖w j‖ := (lt_add_of_pos_right R hr).trans_le hRad
    rw [indicator_of_notMem hj, mul_zero, hF _ hRad',
      diskSmoothedTest_eq_zero_of_radius hF hRad, sub_self, abs_zero]

private theorem integrable_test_mul_configurationDiskCount {J : Type*} [Fintype J]
    (w : J → ℂ) (f : ℂ → ℝ) (hf : Integrable f) (r : ℝ) :
    Integrable (fun z ↦ f z * configurationDiskCount w z r) := by
  have hm : Measurable (fun z ↦ configurationDiskCount w z r) := by
    change Measurable ((fun p : Unit × ℂ ↦ configurationDiskCount w p.2 r) ∘
      (fun z : ℂ ↦ ((),z)))
    exact (measurable_configurationDiskCount_joint (fun _ : Unit ↦ w) measurable_const r).comp
      (measurable_const.prodMk measurable_id)
  apply ((hf.norm).mul_const (Fintype.card J : ℝ)).mono'
    (hf.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  refine Filter.Eventually.of_forall fun z ↦ ?_
  change ‖f z * configurationDiskCount w z r‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (configurationDiskCount_nonneg w z r)]
  exact mul_le_mul_of_nonneg_left (configurationDiskCount_le_card w z r) (norm_nonneg _)

theorem abs_sum_diskSmoothed_sub_le {I J : Type*} [Fintype I] [Fintype J]
    (v : I → ℂ) (w : J → ℂ) (f : ℂ → ℝ) (hf : Integrable f) {r : ℝ} (hr : 0 < r) :
    |(∑ i, diskSmoothedTest f r (v i)) - (∑ j, diskSmoothedTest f r (w j))| ≤
      (Real.pi*r^2)⁻¹ * ∫ z, |f z| * |configurationDiskCount v z r - configurationDiskCount w z r| := by
  rw [sum_diskSmoothedTest_eq_integral_configurationDiskCount v f hf,
    sum_diskSmoothedTest_eq_integral_configurationDiskCount w f hf, ← mul_sub,
    ← integral_sub (integrable_test_mul_configurationDiskCount v f hf r)
      (integrable_test_mul_configurationDiskCount w f hf r),
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Real.pi*r^2)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he (z : ℂ) : f z * configurationDiskCount v z r -
      f z * configurationDiskCount w z r =
      f z * (configurationDiskCount v z r-configurationDiskCount w z r) := by ring
  simp_rw [he]
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
    (Filter.Eventually.of_forall fun z ↦ by
      change ‖f z * (configurationDiskCount v z r - configurationDiskCount w z r)‖ = _
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]))

end NHBandPoisson
