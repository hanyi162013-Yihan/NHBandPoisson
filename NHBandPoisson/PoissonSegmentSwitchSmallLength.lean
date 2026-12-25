module

public import NHBandPoisson.PoissonSegmentMultipleSwitchBound
public import NHBandPoisson.NearestAtomDistanceLogAsymptotic

/-! A single change has the sharp linear small-length probability.
The full count's void probabilities cannot follow an exponential law. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem real_segmentNearestSwitchInteger_one_add_two_le (r : ℝ) (hr : 0 ≤ r) :
    law.real {p | segmentNearestSwitchInteger 0 (r : ℂ) p = 1} +
      law.real {p | 2 ≤ segmentNearestSwitchInteger 0 (r : ℂ) p} = nearestAtomDistanceDisagreement r := by
  let C := segmentNearestSwitchInteger 0 (r : ℂ)
  let A : Set State := {p | C p = 1}
  let B : Set State := {p | 2 ≤ C p}
  let D : Set State := {p | C p = 0}
  have hM : Measurable C := measurable_segmentNearestSwitchInteger _ _
  have hB : MeasurableSet B := measurableSet_le measurable_const hM
  have hD : MeasurableSet D := measurableSet_eq_fun hM measurable_const
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun p hp hq ↦ by
    change C p = 1 at hp
    change 2 ≤ C p at hq
    omega
  have hPart : A ∪ B = Dᶜ := by
    ext p
    change (C p = 1 ∨ 2 ≤ C p) ↔ C p ≠ 0
    omega
  change law.real A + law.real B = _
  rw [← measureReal_union hAB hB, hPart, measureReal_compl hD, probReal_univ]
  have hZero := real_segmentNearestSwitchInteger_zero 0 (r : ℂ)
  rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hr] at hZero
  exact congrArg (1 - ·) hZero

theorem tendsto_real_segmentNearestSwitchInteger_two_le_div :
    Tendsto (fun r : ℝ ↦ law.real {p | 2 ≤ segmentNearestSwitchInteger 0 (r : ℂ) p}/r)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hr : Tendsto (fun r : ℝ ↦ r) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hK : Tendsto (fun r : ℝ ↦ 160*Real.pi^2*r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using hr.const_mul (160*Real.pi^2)
  have hPos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hOne : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ≤ 1 := nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num))
  apply squeeze_zero' (hPos.mono fun _ h ↦ div_nonneg measureReal_nonneg h.le) _ hK
  filter_upwards [hPos,hOne] with r hr h₁
  have h := div_le_div_of_nonneg_right (real_segmentNearestSwitchInteger_two_le hr h₁) hr.le
  refine h.trans_eq ?_
  rw [pow_two r, ← mul_assoc (160*Real.pi^2) r r, mul_div_cancel_right₀ _ hr.ne']

theorem tendsto_real_segmentNearestSwitchInteger_one_div :
    Tendsto (fun r : ℝ ↦ law.real {p | segmentNearestSwitchInteger 0 (r : ℂ) p = 1}/r)
      (𝓝[>] (0 : ℝ)) (𝓝 (4/Real.pi)) := by
  have h := tendsto_nearestAtomDistanceDisagreement_div_zero_pos.sub tendsto_real_segmentNearestSwitchInteger_two_le_div
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioi 0)] with r hr
  rw [← real_segmentNearestSwitchInteger_one_add_two_le r hr.le, add_div, add_sub_cancel_right]

theorem not_forall_segmentNearestSwitchInteger_void_eq_exp (rate : ℝ) :
    ¬ ∀ r : ℝ, 0 ≤ r → law.real {p | segmentNearestSwitchInteger 0 (r : ℂ) p = 0} = Real.exp (-(rate*r)) := by
  intro h
  have hInv : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hZero : Tendsto (fun r : ℝ ↦ Real.log (nearestAtomDistanceProbability r)/r^2)
      atTop (𝓝 0) := by
    have h' := hInv.const_mul (-rate)
    rw [mul_zero] at h'
    apply h'.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hEq := real_segmentNearestSwitchInteger_zero 0 (r : ℂ)
    rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ r)] at hEq
    rw [← hEq, h r (by linarith), Real.log_exp]
    field_simp [show r ≠ 0 by linarith]
    <;> ring
  have hEq := tendsto_nhds_unique hZero tendsto_log_nearestAtomDistanceProbability_div_sq
  linarith [Real.pi_pos]

end NHBandPoisson.PlanarPoissonSample
