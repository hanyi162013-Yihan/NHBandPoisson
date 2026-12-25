module

public import NHBandPoisson.ConditionalLowerTailDeficitUniformProfile
public import NHBandPoisson.PoissonSwitchBridgeEnergyWorstThresholdLocalization

/-! Thresholds that nearly maximize the conditional deficit tail
error concentrate at the unique peak of its first-order profile. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 5000000 in
theorem exists_lowerTailDeficitTailCorrection_peakGap {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∃ γ > (0:ℝ), ∀ t : ℝ, ε ≤ |t-2/β| →
      |lowerTailDeficitTailCorrection β t|+γ ≤ |lowerTailDeficitTailCorrection β (2/β)| := by
  let q : ℝ := 2/β
  let A (t : ℝ) := β*t^2*Real.exp (-β*t)
  let J := lowerTailDeficitTailCorrection β
  let a := max 0 (q-ε)
  let b := q+ε
  have hq : 0 < q := by unfold q; positivity
  have ha : 0 ≤ a := le_max_left _ _
  have haq : a < q := max_lt hq (sub_lt_self q hε)
  have hqb : q < b := lt_add_of_pos_right q hε
  have hA (t : ℝ) : 0 ≤ A t := by unfold A; positivity
  have hEq (t : ℝ) (ht : 0 ≤ t) : |J t| = A t := by
    unfold J lowerTailDeficitTailCorrection
    rw [ite_eq_left ht,neg_mul,abs_neg]
    exact abs_of_nonneg (hA t)
  have hC : Continuous A := by unfold A; fun_prop
  have hD (t : ℝ) : HasDerivAt A (β*(2*t-β*t^2)*Real.exp (-β*t)) t :=
    hasDerivAt_deficitDensityCorrectionPrimitive β t
  have hMono : StrictMonoOn A (Icc 0 q) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 q) hC.continuousOn
    rw [interior_Icc]
    intro t ht
    have ht₀ : 0 < t := ht.1
    have hB : β*t < 2 := by
      have h := (lt_div_iff₀ hβ).mp ht.2
      rwa [mul_comm] at h
    rw [(hD t).deriv,show 2*t-β*t^2 = t*(2-β*t) by ring]
    exact mul_pos (mul_pos hβ (mul_pos ht₀ (sub_pos.mpr hB))) (Real.exp_pos _)
  have hAnti : StrictAntiOn A (Ici q) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici q) hC.continuousOn
    rw [interior_Ici]
    intro t ht
    have ht₀ : 0 < t := hq.trans ht
    have hB : 2 < β*t := by
      have h := (div_lt_iff₀ hβ).mp ht
      rwa [mul_comm] at h
    rw [(hD t).deriv,show 2*t-β*t^2 = t*(2-β*t) by ring]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hβ
      (mul_neg_of_pos_of_neg ht₀ (sub_neg.mpr hB))) (Real.exp_pos _)
  have hAq : A a < A q := hMono ⟨ha,haq.le⟩ ⟨hq.le,le_rfl⟩ haq
  have hBq : A b < A q := hAnti le_rfl hqb.le hqb
  let M := max (A a) (A b)
  have hM : 0 ≤ M := (hA a).trans (le_max_left _ _)
  refine ⟨A q-M,sub_pos.mpr (max_lt hAq hBq),?_⟩
  intro t ht
  have hJ : |J t| ≤ M := by
    by_cases ht₀ : 0 ≤ t
    · rw [hEq t ht₀]
      rcases (le_abs.mp ht) with hRight | hLeft
      · change ε ≤ t-q at hRight
        have hbt : b ≤ t := by unfold b; linarith
        exact (hAnti.antitoneOn hqb.le (hqb.le.trans hbt) hbt).trans (le_max_right _ _)
      · change ε ≤ -(t-q) at hLeft
        have hta : t ≤ a := (show t ≤ q-ε by linarith).trans (le_max_right _ _)
        exact (hMono.monotoneOn ⟨ht₀,hta.trans haq.le⟩ ⟨ha,haq.le⟩ hta).trans (le_max_left _ _)
    · unfold J lowerTailDeficitTailCorrection
      rw [ite_eq_right ht₀,abs_zero]
      exact hM
  change |J t|+(A q-M) ≤ |J q|
  rw [hEq q hq.le]
  linarith

theorem exists_lowerTailDeficitTailCorrection_nearMaximum_localization {β ε : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) :
    ∃ η > (0:ℝ), ∀ S : ℝ → ℝ,
      (∀ t : ℝ, |S t-lowerTailDeficitTailCorrection β t| < η) →
      ∀ t : ℝ, |S (2/β)| ≤ |S t|+η → |t-2/β| < ε := by
  obtain ⟨γ,hγ,hGap⟩ := exists_lowerTailDeficitTailCorrection_peakGap hβ hε
  let J := lowerTailDeficitTailCorrection β
  let q : ℝ := 2/β
  refine ⟨γ/4,by positivity,?_⟩
  intro S hU t hNear
  by_contra! ht
  have hL := abs_sub_abs_le_abs_sub (J q) (S q)
  rw [abs_sub_comm] at hL
  have hR := abs_sub_abs_le_abs_sub (S t) (J t)
  linarith [hL.trans_lt (hU q),hR.trans_lt (hU t),hGap t ht]

theorem eventually_lowerTailDeficit_kolmogorovNearMaximizers
    (μ : ProbabilityMeasure ℝ) {β : ℝ} (hβ : 0 < β)
    (hU : TendstoUniformly (fun x t : ℝ ↦ ((lowerTailDeficitLaw μ x : Measure ℝ).real (Ioi t)-
        (exponentialLowerTailDeficitLimitLaw β hβ : Measure ℝ).real (Ioi t))/x)
      (lowerTailDeficitTailCorrection β) (𝓝[>] (0:ℝ))) :
    ∀ ε > (0:ℝ), ∃ η > (0:ℝ), ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), ∀ t : ℝ,
      let P := lowerTailDeficitLaw μ x
      let Q := exponentialLowerTailDeficitLimitLaw β hβ
      kolmogorovDistance P Q ≤ |(P : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t)|+η*x →
        |t-2/β| < ε := by
  intro ε hε
  obtain ⟨η,hη,hLoc⟩ := exists_lowerTailDeficitTailCorrection_nearMaximum_localization hβ hε
  refine ⟨η,hη,?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp hU η hη,
    show ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin] with x hU hx t
  intro P Q hNear
  let T (u : ℝ) := (P : Measure ℝ).real (Ioi u)-(Q : Measure ℝ).real (Ioi u)
  have hClose (u : ℝ) : |T u/x-lowerTailDeficitTailCorrection β u| < η := by
    simpa only [Real.dist_eq,abs_sub_comm] using hU u
  apply hLoc (fun u ↦ T u/x) hClose t
  simp only [abs_div,abs_of_pos hx]
  have h := (abs_probability_tail_difference_le_kolmogorovDistance P Q (2/β)).trans hNear
  exact (div_le_div_of_nonneg_right h hx.le).trans_eq (by field_simp; rfl)

theorem exists_kolmogorovMaximizer_of_realDensities (P Q : ProbabilityMeasure ℝ)
    {f g : ℝ → ℝ} (hP : (P : Measure ℝ) = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)))
    (hQ : (Q : Measure ℝ) = volume.withDensity (fun t ↦ ENNReal.ofReal (g t))) :
    ∃ t, IsKolmogorovMaximizer P Q t := by
  have hNull {ν : ProbabilityMeasure ℝ} {h : ℝ → ℝ}
      (hν : (ν : Measure ℝ) = volume.withDensity (fun t ↦ ENNReal.ofReal (h t))) (t : ℝ) :
      (ν : Measure ℝ) {t} = 0 := by
    rw [hν,withDensity_apply _ (measurableSet_singleton _),Measure.restrict_singleton,measure_singleton,
      zero_smul,lintegral_zero_measure]
  have hC (ν : ProbabilityMeasure ℝ) (hν : ∀ t, (ν : Measure ℝ) {t} = 0) :
      Continuous (fun t : ℝ ↦ (ν : Measure ℝ).real (Ioi t)) := by
    simp_rw [probability_tail_eq_one_sub_cdf]
    exact continuous_const.sub (continuous_cdf_of_singletons_null _ hν)
  exact kolmogorovDistance_attained_of_continuous_tail_difference P Q
    ((hC P (hNull hP)).sub (hC Q (hNull hQ)))

namespace PlanarPoissonSample

def SwitchBridgeEnergySmallDeficitWorstThresholdLimit (μ : ProbabilityMeasure ℝ)
    (β : ℝ) (hβ : 0 < β) : Prop :=
  let P := lowerTailDeficitLaw μ
  let Q := exponentialLowerTailDeficitLimitLaw β hβ
  (∀ x > 0, ∃ t, IsKolmogorovMaximizer (P x) Q t) ∧
    ∀ ε > (0:ℝ), ∃ η > (0:ℝ), ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), ∀ t : ℝ,
      kolmogorovDistance (P x) Q ≤
        |(P x : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t)|+η*x →
      |t-2/β| < ε

private theorem switchBridgeEnergySmallDeficitWorstThresholdLimit_of_density
    (μ : ProbabilityMeasure ℝ) {f : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hD : SwitchBridgeEnergySmallDeficitDensityLimit μ f β hβ)
    (hU : TendstoUniformly (fun x t : ℝ ↦ ((lowerTailDeficitLaw μ x : Measure ℝ).real (Ioi t)-
        (exponentialLowerTailDeficitLimitLaw β hβ : Measure ℝ).real (Ioi t))/x)
      (lowerTailDeficitTailCorrection β) (𝓝[>] (0:ℝ))) :
    SwitchBridgeEnergySmallDeficitWorstThresholdLimit μ β hβ :=
  ⟨fun x hx ↦ exists_kolmogorovMaximizer_of_realDensities _ _
      (hD.1 x hx) (g:=ProbabilityTheory.exponentialPDFReal β) rfl,
    eventually_lowerTailDeficit_kolmogorovNearMaximizers μ hβ hU⟩

theorem poissonSwitchBridgeEnergyRawLaw_smallDeficit_worstThresholdLimit :
    let β := poissonSwitchVarianceRate/8
    let hβ : 0 < β := by positivity [poissonSwitchVarianceRate_pos]
    SwitchBridgeEnergySmallDeficitWorstThresholdLimit poissonSwitchBridgeEnergyRawLaw β hβ :=
  switchBridgeEnergySmallDeficitWorstThresholdLimit_of_density _ _
    poissonSwitchBridgeEnergyRawLaw_smallDeficit_densityLimit
    poissonSwitchBridgeEnergyRawLaw_smallDeficit_uniformTailProfile

theorem poissonCountNormalizedSwitchBridgeEnergyLimitLaw_smallDeficit_worstThresholdLimit :
    let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
    let hβ : 0 < β := by positivity [poissonSwitchVarianceRate_pos]
    SwitchBridgeEnergySmallDeficitWorstThresholdLimit poissonCountNormalizedSwitchBridgeEnergyLimitLaw β hβ :=
  switchBridgeEnergySmallDeficitWorstThresholdLimit_of_density _ _
    poissonCountNormalizedSwitchBridgeEnergyLimitLaw_smallDeficit_densityLimit
    poissonCountNormalizedSwitchBridgeEnergyLimitLaw_smallDeficit_uniformTailProfile

end PlanarPoissonSample

end NHBandPoisson
