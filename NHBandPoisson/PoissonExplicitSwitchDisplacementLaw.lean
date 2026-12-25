module

public import NHBandPoisson.PoissonConditionalSwitchDisplacementLimit
public import NHBandPoisson.PoissonCenteredSwitchMarkProbability
public import NHBandPoisson.PoissonNearestSingleSwitchLimit
public import NHBandPoisson.SingletonKernelVariation

/-! The equal-radius polar gap limit is the stationary displacement law
of a typical switch. The identification compares the mean mark measure
on a short window with the displacement of its unique switch on the
event that the two endpoint winners are the only competitors. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

set_option synthInstance.maxSize 1024

def switchGoodEndpointEvent (r : ℝ) : Set State :=
  distinctNearestPairEvent 0 (r:ℂ) ∩ (thirdRadialNearEvent r)ᶜ

theorem measurableSet_switchGoodEndpointEvent (r : ℝ) : MeasurableSet (switchGoodEndpointEvent r) :=
  (measurableSet_distinctNearestPairEvent _ _).inter (measurableSet_thirdRadialNearEvent r).compl

theorem tendsto_real_distinctNearestPairEvent_div :
    Tendsto (fun r : ℝ ↦ law.real (distinctNearestPairEvent 0 (r:ℂ))/r)
      (𝓝[>] (0:ℝ)) (𝓝 (4/Real.pi)) := by
  apply tendsto_nearestAtomDistanceDisagreement_div_zero_pos.congr'
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r ∈ Ioi 0)] with r hr
  rw [real_distinctNearestPairEvent_eq,dist_zero_left,Complex.norm_real,Real.norm_of_nonneg hr.le]
  rfl

theorem real_restrict_distinctNearestPairEvent_map_eq_mul_cond
    {Y : Type*} [MeasurableSpace Y] {F : State → Y} (hF : Measurable F)
    {r : ℝ} (hr : 0 < r) {B : Set Y} (hB : MeasurableSet B) :
    ((law.restrict (distinctNearestPairEvent 0 (r:ℂ))).map F).real B =
      law.real (distinctNearestPairEvent 0 (r:ℂ)) *
        ((cond law (distinctNearestPairEvent 0 (r:ℂ))).map F).real B := by
  let D := distinctNearestPairEvent 0 (r:ℂ)
  have hNe : (0:ℂ) ≠ (r:ℂ) := by exact_mod_cast hr.ne'.symm
  have hPos : 0 < law.real D := real_distinctNearestPairEvent_pos hNe
  change ((law.restrict D).map F).real B = law.real D * ((cond law D).map F).real B
  simp only [measureReal_def]
  rw [Measure.map_apply hF hB,Measure.restrict_apply (hF hB),
    Measure.map_apply hF hB,cond_apply (measurableSet_distinctNearestPairEvent _ _) law,
    ENNReal.toReal_mul,ENNReal.toReal_inv,inter_comm]
  change law.real (D ∩ F ⁻¹' B) =
    law.real D * ((law.real D)⁻¹ * law.real (D ∩ F ⁻¹' B))
  rw [← mul_assoc,mul_inv_cancel₀ hPos.ne',one_mul]

theorem tendsto_real_switchGoodEndpointEvent_div :
    Tendsto (fun r : ℝ ↦ law.real (switchGoodEndpointEvent r)/r)
      (𝓝[>] (0:ℝ)) (𝓝 (4/Real.pi)) := by
  have h := tendsto_real_distinctNearestPairEvent_div.mul tendsto_real_cond_noThirdRadialNear
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r ∈ Ioi 0)] with r hr
  have hMass := real_restrict_distinctNearestPairEvent_map_eq_mul_cond measurable_id hr
    (measurableSet_thirdRadialNearEvent r).compl
  simp only [Measure.map_id,measureReal_def,
    Measure.restrict_apply (measurableSet_thirdRadialNearEvent r).compl,inter_comm] at hMass
  change law.real (switchGoodEndpointEvent r) =
    law.real (distinctNearestPairEvent 0 (r:ℂ)) *
      (cond law (distinctNearestPairEvent 0 (r:ℂ))).real (thirdRadialNearEvent r)ᶜ at hMass
  rw [hMass]
  ring

def poissonCenteredSwitchMarkProbability : ProbabilityMeasure (ℂ × ℂ) :=
  ⟨poissonCenteredSwitchMarkLaw,inferInstance⟩

theorem real_poissonCenteredSwitchMarkIntensity_eq (B : Set (ℂ × ℂ)) :
    poissonCenteredSwitchMarkIntensity.real B = (4/Real.pi) * poissonCenteredSwitchMarkLaw.real B := by
  simp only [poissonCenteredSwitchMarkLaw,measureReal_def]
  rw [Measure.smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  change _ = (4/Real.pi) * ((Real.pi/4) * poissonCenteredSwitchMarkIntensity.real B)
  rw [← mul_assoc,show (4/Real.pi)*(Real.pi/4) = 1 by field_simp [Real.pi_ne_zero],one_mul]
  rfl

theorem real_law_bind_poissonSwitchDisplacementWindow {r : ℝ} (hr : 0 ≤ r)
    (B : Set (ℂ × ℂ)) :
    (law.bind (poissonSwitchDisplacementWindow r)).real B =
      r * poissonCenteredSwitchMarkIntensity.real B := by
  rw [law_bind_poissonSwitchDisplacementWindow,measureReal_def,Measure.smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hr]
  rfl

theorem abs_real_markIntensity_sub_conditionalEndpoint_le {r : ℝ} (hr : 0 < r)
    {B : Set (ℂ × ℂ)} (hB : MeasurableSet B) :
    |poissonCenteredSwitchMarkIntensity.real B -
      law.real (distinctNearestPairEvent 0 (r:ℂ))/r *
        (conditionalSwitchEndpointDisplacementProbability r : Measure (ℂ × ℂ)).real B| ≤
    (4/Real.pi-law.real (switchGoodEndpointEvent r)/r) +
      (law.real (distinctNearestPairEvent 0 (r:ℂ))/r-law.real (switchGoodEndpointEvent r)/r) := by
  have hF := measurable_switchEndpointDisplacements r
  have hAE : ∀ᵐ p ∂law, p ∈ switchGoodEndpointEvent r →
    poissonSwitchDisplacementWindow r p = Measure.dirac (switchEndpointDisplacements r p) := by
    filter_upwards [ae_singleNearestSwitch_of_distinct_of_not_thirdRadialNear hr] with p hp hG
    exact poissonSwitchDisplacementWindow_eq_dirac_of_singleNearestSwitch hr (hp hG.1 hG.2)
  have : IsFiniteMeasure (law.bind (poissonSwitchDisplacementWindow r)) := by
    rw [law_bind_poissonSwitchDisplacementWindow]
    refine ⟨?_⟩
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have h := abs_real_bind_sub_restrict_map_le_of_singleton law
    (measurable_poissonSwitchDisplacementWindow r) hF (measurableSet_switchGoodEndpointEvent r)
    inter_subset_left hAE B
  have hI : poissonCenteredSwitchMarkIntensity.real univ = 4/Real.pi := by
    rw [measureReal_def,poissonCenteredSwitchMarkIntensity_univ,ENNReal.toReal_ofReal (by positivity)]
  have hUniv : ((law.restrict (distinctNearestPairEvent 0 (r:ℂ))).map
      (switchEndpointDisplacements r)).real univ = law.real (distinctNearestPairEvent 0 (r:ℂ)) := by
    rw [measureReal_def,Measure.map_apply hF MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
    rfl
  rw [real_law_bind_poissonSwitchDisplacementWindow hr.le,
    real_law_bind_poissonSwitchDisplacementWindow hr.le,hI,hUniv,
    real_restrict_distinctNearestPairEvent_map_eq_mul_cond hF hr hB,
    ← conditionalSwitchEndpointDisplacementProbability_toMeasure hr] at h
  have hd := div_le_div_of_nonneg_right h hr.le
  rw [show |r * poissonCenteredSwitchMarkIntensity.real B -
      law.real (distinctNearestPairEvent 0 (r:ℂ)) *
        (conditionalSwitchEndpointDisplacementProbability r : Measure (ℂ × ℂ)).real B| / r =
      |(r * poissonCenteredSwitchMarkIntensity.real B -
      law.real (distinctNearestPairEvent 0 (r:ℂ)) *
        (conditionalSwitchEndpointDisplacementProbability r : Measure (ℂ × ℂ)).real B) / r| by
      rw [abs_div,abs_of_pos hr],sub_div,add_div,sub_div,sub_div,
    mul_div_cancel_left₀ _ hr.ne',mul_div_cancel_left₀ _ hr.ne',mul_div_right_comm] at hd
  exact hd

theorem abs_real_conditionalEndpoint_sub_markLaw_le {r : ℝ} (hr : 0 < r)
    {B : Set (ℂ × ℂ)} (hB : MeasurableSet B) :
    |(conditionalSwitchEndpointDisplacementProbability r : Measure (ℂ × ℂ)).real B -
      poissonCenteredSwitchMarkLaw.real B| ≤
    ((4/Real.pi-law.real (switchGoodEndpointEvent r)/r) +
      (law.real (distinctNearestPairEvent 0 (r:ℂ))/r-law.real (switchGoodEndpointEvent r)/r) +
      |law.real (distinctNearestPairEvent 0 (r:ℂ))/r-4/Real.pi|)/(4/Real.pi) := by
  let k := (4/Real.pi : ℝ)
  let x := law.real (distinctNearestPairEvent 0 (r:ℂ))/r
  let g := law.real (switchGoodEndpointEvent r)/r
  let m := (conditionalSwitchEndpointDisplacementProbability r : Measure (ℂ × ℂ)).real B
  let p := poissonCenteredSwitchMarkLaw.real B
  have hk : 0 < k := by dsimp [k]; positivity
  have h : |k*p-x*m| ≤ (k-g)+(x-g) := by
    have h := abs_real_markIntensity_sub_conditionalEndpoint_le hr hB
    rw [real_poissonCenteredSwitchMarkIntensity_eq] at h
    exact h
  have hm : |m| ≤ 1 := by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  change |m-p| ≤ ((k-g)+(x-g)+|x-k|)/k
  apply (le_div_iff₀ hk).mpr
  rw [mul_comm,show k*|m-p| = |k*(p-m)| by rw [abs_mul,abs_of_pos hk,abs_sub_comm m p]]
  have hDiff : k*(p-m) = (k*p-x*m)+(x-k)*m := by ring
  rw [hDiff]
  exact (abs_add_le _ _).trans (add_le_add h (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hm))

theorem tendsto_conditionalSwitchEndpointDisplacementProbability_markLaw :
    Tendsto conditionalSwitchEndpointDisplacementProbability (𝓝[>] (0:ℝ))
      (𝓝 poissonCenteredSwitchMarkProbability) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro r hr
  apply tendsto_probabilityMeasure_of_tendsto_of_eventVariation
    (conditionalSwitchEndpointDisplacementProbability ∘ r)
    (fun _ : ℕ ↦ poissonCenteredSwitchMarkProbability) _ tendsto_const_nhds
  intro ε hε
  let k := (4/Real.pi : ℝ)
  have hK : k ≠ 0 := by dsimp [k]; positivity
  have hX := tendsto_real_distinctNearestPairEvent_div
  have hG := tendsto_real_switchGoodEndpointEvent_div
  have hLim := ((((tendsto_const_nhds (x := k)).sub hG).add (hX.sub hG)).add
    ((continuous_abs.tendsto _).comp (hX.sub (tendsto_const_nhds (x := k))))).div_const k
  have hBound : Tendsto (fun r : ℝ ↦
    ((k-law.real (switchGoodEndpointEvent r)/r) +
      (law.real (distinctNearestPairEvent 0 (r:ℂ))/r-law.real (switchGoodEndpointEvent r)/r) +
      |law.real (distinctNearestPairEvent 0 (r:ℂ))/r-k|)/k) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    change Tendsto _ (𝓝[>] (0:ℝ)) (𝓝 (((k-k)+(k-k)+|k-k|)/k)) at hLim
    simpa only [Function.comp_apply,sub_self,abs_zero,zero_add,zero_div] using hLim
  filter_upwards [hr.eventually (hBound (Iio_mem_nhds hε)),
    hr.eventually (self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), x ∈ Ioi 0)]
    with n hSmall hPos B hB
  exact (abs_real_conditionalEndpoint_sub_markLaw_le hPos hB).trans_lt hSmall

theorem poissonCenteredSwitchMarkProbability_eq_gapLimit :
    poissonCenteredSwitchMarkProbability = nearestGapLimitDisplacementProbability :=
  tendsto_nhds_unique tendsto_conditionalSwitchEndpointDisplacementProbability_markLaw
    tendsto_conditionalSwitchEndpointDisplacementProbability

end NHBandPoisson.PlanarPoissonSample
