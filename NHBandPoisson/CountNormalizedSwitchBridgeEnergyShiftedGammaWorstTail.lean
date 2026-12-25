module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyShiftedGammaTailProfile
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyShiftedGammaTailLower
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyMomentMatchedSharp
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyTruncationSharp

/-! Uniform convergence of the signed error identifies the positive
leading constant of the error maximized over all thresholds. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace NHBandPoisson

private theorem tendsto_iSup_abs_of_tendstoUniformly {ι α : Type*} [Nonempty α]
    {l : Filter ι} {F : ι → α → ℝ} {G : α → ℝ}
    (h : TendstoUniformly F G l) (hF : ∀ n, BddAbove (range fun x ↦ |F n x|))
    (hG : BddAbove (range fun x ↦ |G x|)) :
    Tendsto (fun n ↦ ⨆ x, |F n x|) l (𝓝 (⨆ x, |G x|)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp h (ε/2) (half_pos hε)] with n hn
  have hd (x : α) : |(|F n x|-|G x|)| ≤ ε/2 := by
    have hh := (hn x).le
    rw [Real.dist_eq,abs_sub_comm (G x)] at hh
    refine abs_le.mpr ⟨?_,(abs_sub_abs_le_abs_sub _ _).trans hh⟩
    have hr := abs_sub_abs_le_abs_sub (G x) (F n x)
    rw [abs_sub_comm (G x)] at hr
    linarith [hr.trans hh]
  have h₁ : (⨆ x, |F n x|) ≤ (⨆ x, |G x|)+ε/2 := by
    apply ciSup_le
    intro x
    linarith [(abs_le.mp (hd x)).2,le_ciSup hG x]
  have h₂ : (⨆ x, |G x|) ≤ (⨆ x, |F n x|)+ε/2 := by
    apply ciSup_le
    intro x
    linarith [(abs_le.mp (hd x)).1,le_ciSup (hF n) x]
  rw [Real.dist_eq]
  exact (abs_le.mpr ⟨by linarith,by linarith⟩ : |(⨆ x, |F n x|)-(⨆ x, |G x|)| ≤ ε/2).trans_lt
    (half_lt_self hε)

private theorem iSup_mul_nonneg {α : Type*} [Nonempty α] {f : α → ℝ}
    (hf : BddAbove (range f)) {a : ℝ} (ha : 0 ≤ a) :
    (⨆ x, a*f x) = a*(⨆ x, f x) := by
  rcases eq_or_lt_of_le ha with h | h
  · simp [← h]
  obtain ⟨b,hb⟩ := hf
  have hG : BddAbove (range fun x ↦ a*f x) := by
    refine ⟨a*b,?_⟩
    rintro _ ⟨x,rfl⟩
    exact mul_le_mul_of_nonneg_left (hb (mem_range_self x)) ha
  apply le_antisymm (ciSup_le fun x ↦ mul_le_mul_of_nonneg_left (le_ciSup ⟨b,hb⟩ x) ha)
  rw [mul_comm]
  apply (le_div_iff₀ h).mp
  apply ciSup_le
  intro x
  apply (le_div_iff₀ h).mpr
  rw [mul_comm]
  exact le_ciSup hG x

def kolmogorovDistance (P Q : ProbabilityMeasure ℝ) : ℝ :=
  ⨆ x : ℝ, |(P:Measure ℝ).real (Ioi x)-(Q:Measure ℝ).real (Ioi x)|

theorem abs_probability_tail_difference_le_kolmogorovDistance
    (P Q : ProbabilityMeasure ℝ) (x : ℝ) :
    |(P:Measure ℝ).real (Ioi x)-(Q:Measure ℝ).real (Ioi x)| ≤ kolmogorovDistance P Q := by
  unfold kolmogorovDistance
  refine le_ciSup (f := fun t : ℝ ↦ |(P:Measure ℝ).real (Ioi t)-(Q:Measure ℝ).real (Ioi t)|) ?_ x
  refine ⟨1,?_⟩
  rintro _ ⟨t,rfl⟩
  have hp₀ : 0 ≤ (P:Measure ℝ).real (Ioi t) := ENNReal.toReal_nonneg
  have hq₀ : 0 ≤ (Q:Measure ℝ).real (Ioi t) := ENNReal.toReal_nonneg
  have hp₁ : (P:Measure ℝ).real (Ioi t) ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hq₁ : (Q:Measure ℝ).real (Ioi t) ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  exact abs_le.mpr ⟨by linarith,by linarith⟩

set_option maxHeartbeats 2000000 in
theorem positive_tendsto_scaled_kolmogorovDistance_of_uniform_tail_profile
    (p : ℕ) (P : ProbabilityMeasure ℝ) (Q : ℕ → ProbabilityMeasure ℝ)
    {J : ℝ → ℝ} {a c M : ℝ} (hc : 0 < c) (hM : ∀ t, |J t| ≤ M)
    (hProfile : TendstoUniformly (fun (N : ℕ) (x : ℝ) ↦ (N:ℝ)^p*
      ((P:Measure ℝ).real (Ioi x)-(Q N:Measure ℝ).real (Ioi x)))
      (fun x ↦ a*J (x/c)) atTop)
    (hLower : ∃ d : ℝ, 0 < d ∧ ∀ᶠ N : ℕ in atTop, ∃ x : ℝ,
      d/(N:ℝ)^p < |(P:Measure ℝ).real (Ioi x)-(Q N:Measure ℝ).real (Ioi x)|) :
    let κ := |a| *(⨆ t, |J t|)
    0 < κ ∧ Tendsto (fun N : ℕ ↦ (N:ℝ)^p*kolmogorovDistance P (Q N)) atTop (𝓝 κ) := by
  intro κ
  let f (N : ℕ) (x : ℝ) := (P:Measure ℝ).real (Ioi x)-(Q N:Measure ℝ).real (Ioi x)
  let G (x : ℝ) := a*J (x/c)
  have hf (N : ℕ) : BddAbove (range fun x ↦ |f N x|) := by
    refine ⟨1,?_⟩
    rintro _ ⟨x,rfl⟩
    have hp : 0 ≤ (P:Measure ℝ).real (Ioi x) := ENNReal.toReal_nonneg
    have hq : 0 ≤ (Q N:Measure ℝ).real (Ioi x) := ENNReal.toReal_nonneg
    have hP : (P:Measure ℝ).real (Ioi x) ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have hQ : (Q N:Measure ℝ).real (Ioi x) ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    exact abs_le.mpr ⟨by unfold f; linarith,by unfold f; linarith⟩
  have hGF (x : ℝ) : |G x| = |a| * |J (x/c)| := by
    unfold G
    rw [abs_mul]
  have hF (N : ℕ) : BddAbove (range fun x ↦ |(N:ℝ)^p*f N x|) := by
    obtain ⟨B,hB⟩ := hf N
    refine ⟨(N:ℝ)^p*B,?_⟩
    rintro _ ⟨x,rfl⟩
    change |(N:ℝ)^p*f N x| ≤ (N:ℝ)^p*B
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^p)]
    exact mul_le_mul_of_nonneg_left (hB (mem_range_self x)) (by positivity)
  have hG : BddAbove (range fun x ↦ |G x|) := by
    refine ⟨|a| * M,?_⟩
    rintro _ ⟨x,rfl⟩
    change |G x| ≤ |a| * M
    rw [hGF]
    exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
  have hSup : (⨆ x, |G x|) = κ := by
    change (⨆ x, |G x|) = |a| * (⨆ t, |J t|)
    simp_rw [hGF]
    rw [iSup_mul_nonneg (f := fun x ↦ |J (x/c)|) ⟨M,by rintro _ ⟨x,rfl⟩; exact hM _⟩ (abs_nonneg _)]
    congr 1
    have hRange : range (fun x ↦ |J (x/c)|) = range (fun t ↦ |J t|) := by
      ext y
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨x/c,rfl⟩
      · rintro ⟨t,rfl⟩
        exact ⟨t*c,by change |J (t*c/c)| = |J t|; rw [mul_div_cancel_right₀ _ hc.ne']⟩
    exact congrArg sSup hRange
  have hSupN (N : ℕ) : (⨆ x, |(N:ℝ)^p*f N x|) =
      (N:ℝ)^p*kolmogorovDistance P (Q N) := by
    simp_rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^p)]
    exact iSup_mul_nonneg (hf N) (by positivity)
  have hConv := tendsto_iSup_abs_of_tendstoUniformly
    (F := fun (N : ℕ) x ↦ (N:ℝ)^p*f N x) (G := G) hProfile hF hG
  simp_rw [hSupN,hSup] at hConv
  refine ⟨?_,hConv⟩
  obtain ⟨d,hd,hLower⟩ := hLower
  have hLower' : ∀ᶠ N : ℕ in atTop, d ≤ (N:ℝ)^p*kolmogorovDistance P (Q N) := by
    filter_upwards [hLower,eventually_gt_atTop (0:ℕ)] with N hN hN₀
    obtain ⟨x,hx⟩ := hN
    have hPow : 0 < (N:ℝ)^p := pow_pos (by exact_mod_cast hN₀) _
    have hx' : d < |f N x| *(N:ℝ)^p := (div_lt_iff₀ hPow).mp hx
    rw [mul_comm] at hx'
    exact hx'.le.trans (mul_le_mul_of_nonneg_left (le_ciSup (hf N) x) hPow.le)
  have hdκ : d ≤ κ := le_of_tendsto_of_tendsto tendsto_const_nhds hConv hLower'
  exact hd.trans_le hdκ

end NHBandPoisson

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyShiftedGammaWorstTailError (N : ℕ) : ℝ :=
  kolmogorovDistance poissonCountNormalizedSwitchBridgeEnergyLimitLaw
    (poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw N)

set_option maxHeartbeats 2000000 in
theorem exists_tendsto_seventh_power_mul_shiftedGamma_worstTailError :
    ∃ g D H J : ℝ → ℝ,
      (∀ t, HasDerivAt g (D t) t) ∧
      (∀ t, HasDerivAt D (H t) t) ∧
      (∀ t, HasDerivAt H (J t) t) ∧
      (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
        unitIntervalPathEnergy).real (Ioi s) -
        ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          unitIntervalPathEnergy).real (Ioi t) = ∫ u in s..t, g u) ∧
      let κ := 8*(poissonSwitchVarianceRate/Real.pi^2)^4/175*(⨆ t, |J t|)
      0 < κ ∧ Tendsto (fun N : ℕ ↦ (N:ℝ)^7*poissonSwitchBridgeEnergyShiftedGammaWorstTailError N)
        atTop (𝓝 κ) := by
  obtain ⟨g,D,H,J,hD,hH,hJ,hTail,⟨M,hM⟩,hProfile⟩ :=
    exists_tendstoUniformly_seventh_power_mul_shiftedGamma_tail_difference
  refine ⟨g,D,H,J,hD,hH,hJ,hTail,?_⟩
  have h := positive_tendsto_scaled_kolmogorovDistance_of_uniform_tail_profile 7
    _ _ (by positivity : 0 < (4/Real.pi)⁻¹) hM hProfile
    exists_pos_eventually_shiftedGamma_tail_error_ge_seventh_power
  simpa only [abs_neg,abs_of_nonneg (by positivity :
    0 ≤ 8*(poissonSwitchVarianceRate/Real.pi^2)^4/175),poissonSwitchBridgeEnergyShiftedGammaWorstTailError] using h

theorem exists_compensated_energy_kolmogorovDistance_limits :
    ∃ g D H J : ℝ → ℝ,
      (∀ t, HasDerivAt g (D t) t) ∧
      (∀ t, HasDerivAt D (H t) t) ∧
      (∀ t, HasDerivAt H (J t) t) ∧
      (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
        unitIntervalPathEnergy).real (Ioi s) -
        ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          unitIntervalPathEnergy).real (Ioi t) = ∫ u in s..t, g u) ∧
      let a := poissonSwitchVarianceRate/Real.pi^2
      let κ₃ := (a^2/3)*(⨆ t, |D t|)
      let κ₅ := (4*a^3/15)*(⨆ t, |H t|)
      let κ₇ := (8*a^4/175)*(⨆ t, |J t|)
      let P := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
      (0 < κ₃ ∧ Tendsto (fun N : ℕ ↦ (N:ℝ)^3*kolmogorovDistance P
        (poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw N)) atTop (𝓝 κ₃)) ∧
      (0 < κ₅ ∧ Tendsto (fun N : ℕ ↦ (N:ℝ)^5*kolmogorovDistance P
        (poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N)) atTop (𝓝 κ₅)) ∧
      (0 < κ₇ ∧ Tendsto (fun N : ℕ ↦ (N:ℝ)^7*kolmogorovDistance P
        (poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw N)) atTop (𝓝 κ₇)) := by
  obtain ⟨g,D,H,J,hD,hH,hJ,hTail,⟨M,hB⟩,h₃,h₅,h₇⟩ :=
    exists_tendstoUniformly_compensated_energy_tail_profiles
  refine ⟨g,D,H,J,hD,hH,hJ,hTail,?_⟩
  intro a κ₃ κ₅ κ₇ P
  have hc : 0 < (4/Real.pi)⁻¹ := by positivity
  have h₃' := positive_tendsto_scaled_kolmogorovDistance_of_uniform_tail_profile
    3 P _ hc (fun t ↦ (hB t).1) h₃ exists_pos_eventually_tail_error_ge_invCube
  have h₅' := positive_tendsto_scaled_kolmogorovDistance_of_uniform_tail_profile
    5 P _ hc (fun t ↦ (hB t).2.1) h₅ exists_pos_eventually_momentMatched_tail_error_ge_fifth_power
  have h₇' := positive_tendsto_scaled_kolmogorovDistance_of_uniform_tail_profile
    7 P _ hc (fun t ↦ (hB t).2.2) h₇ exists_pos_eventually_shiftedGamma_tail_error_ge_seventh_power
  have hA : 0 ≤ poissonSwitchVarianceRate/Real.pi^2 :=
    div_nonneg poissonSwitchVarianceRate_pos.le (by positivity)
  refine ⟨?_,?_,?_⟩
  · change 0 < κ₃ ∧ _
    simpa only [κ₃,a,abs_neg,abs_of_nonneg (by positivity : (0:ℝ) ≤ (poissonSwitchVarianceRate/Real.pi^2)^2/3)]
      using h₃'
  · change 0 < κ₅ ∧ _
    simpa only [κ₅,a,abs_of_nonneg (by positivity : (0:ℝ) ≤ 4*(poissonSwitchVarianceRate/Real.pi^2)^3/15)]
      using h₅'
  · change 0 < κ₇ ∧ _
    simpa only [κ₇,a,abs_neg,abs_of_nonneg (by positivity : (0:ℝ) ≤ 8*(poissonSwitchVarianceRate/Real.pi^2)^4/175)]
      using h₇'

end NHBandPoisson.PlanarPoissonSample
