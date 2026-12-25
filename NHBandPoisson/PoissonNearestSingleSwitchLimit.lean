module

public import NHBandPoisson.PoissonNearestSegmentTwoAtoms
public import NHBandPoisson.PoissonNearestPairBisectorLimit

/-! Under distinct endpoint selections, with probability tending to
one there is just one switch of the nearest atom along the segment. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem real_cond_thirdRadialNear_le {r : ℝ} (hr : 0 < r) (h₁ : r ≤ 1) :
    (cond law (distinctNearestPairEvent 0 (r : ℂ))).real (thirdRadialNearEvent r) ≤
      160*Real.pi^2*r^2 / nearestAtomDistanceDisagreement r := by
  let D := distinctNearestPairEvent 0 (r : ℂ)
  have hNe : (0 : ℂ) ≠ (r : ℂ) := by exact_mod_cast hr.ne'.symm
  have hPos : 0 < law.real D := real_distinctNearestPairEvent_pos hNe
  have hMass : law.real D = nearestAtomDistanceDisagreement r := by
    rw [show D = distinctNearestPairEvent 0 (r : ℂ) from rfl, real_distinctNearestPairEvent_eq,
      dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hr.le]
    rfl
  have hD : MeasurableSet D := measurableSet_distinctNearestPairEvent _ _
  change (cond law D).real (thirdRadialNearEvent r) ≤ _
  rw [measureReal_def, cond_apply hD law, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← hMass]
  change (law.real D)⁻¹ * law.real (D ∩ thirdRadialNearEvent r) ≤ _
  rw [← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right ((measureReal_mono inter_subset_right).trans
    (real_thirdRadialNearEvent_le hr.le h₁)) hPos.le

theorem tendsto_real_cond_thirdRadialNear :
    Tendsto (fun r : ℝ ↦ (cond law (distinctNearestPairEvent 0 (r : ℂ))).real (thirdRadialNearEvent r))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hRate := tendsto_nearestAtomDistanceDisagreement_div_zero_pos
  have hr : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hBound : Tendsto (fun r : ℝ ↦ 160*Real.pi^2*r / (nearestAtomDistanceDisagreement r / r))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hr.const_mul (160*Real.pi^2)).div hRate (show 4/Real.pi ≠ 0 by positivity)
    change Tendsto (fun r : ℝ ↦ 160*Real.pi^2*r / (nearestAtomDistanceDisagreement r / r))
      (𝓝[>] (0 : ℝ)) (𝓝 (160*Real.pi^2*0/(4/Real.pi))) at h
    simpa only [mul_zero, zero_div] using h
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) _ hBound
  have hPos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hOne : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num))
  filter_upwards [hPos, hOne] with r hr h₁
  have hEq : 160*Real.pi^2*r / (nearestAtomDistanceDisagreement r / r) =
      160*Real.pi^2*r^2 / nearestAtomDistanceDisagreement r := by rw [div_div_eq_mul_div]; ring
  rw [hEq]
  exact real_cond_thirdRadialNear_le hr h₁

theorem ae_singleNearestSwitch_on_conditioned_goodEvent {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂cond law (distinctNearestPairEvent 0 (r : ℂ)),
      x ∉ thirdRadialNearEvent r → singleNearestSwitch r x := by
  let D := distinctNearestPairEvent 0 (r : ℂ)
  have hD : MeasurableSet D := measurableSet_distinctNearestPairEvent _ _
  have hE : ∀ᵐ x ∂cond law D, x ∈ D := by
    rw [ae_iff]
    have hEmpty : D ∩ {a | a ∉ D} = ∅ := by ext a; simp
    rw [cond_apply hD law, hEmpty, measure_empty, mul_zero]
  have hA : ∀ᵐ x ∂cond law D, x ∈ D → x ∉ thirdRadialNearEvent r → singleNearestSwitch r x :=
    (ae_singleNearestSwitch_of_distinct_of_not_thirdRadialNear hr).filter_mono cond_absolutelyContinuous.ae_le
  exact hE.mp hA

theorem tendsto_real_cond_noThirdRadialNear :
    Tendsto (fun r : ℝ ↦ (cond law (distinctNearestPairEvent 0 (r : ℂ))).real (thirdRadialNearEvent r)ᶜ)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_real_cond_thirdRadialNear
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioi 0)] with r hr
  have hNe : (0 : ℂ) ≠ (r : ℂ) := by exact_mod_cast (ne_of_gt (show 0 < r from hr)).symm
  have hPos := real_distinctNearestPairEvent_pos hNe
  have hE : law (distinctNearestPairEvent 0 (r : ℂ)) ≠ 0 :=
    fun hz ↦ hPos.ne' (by simp [measureReal_def,hz])
  have : IsProbabilityMeasure (cond law (distinctNearestPairEvent 0 (r : ℂ))) := cond_isProbabilityMeasure hE
  rw [measureReal_compl (measurableSet_thirdRadialNearEvent r), probReal_univ]

end NHBandPoisson.PlanarPoissonSample
