module

public import NHBandPoisson.PoissonSwitchBridgeEnergyWorstThresholdAttainment
public import NHBandPoisson.FiniteEnergyApproximationTailContinuity
public import NHBandPoisson.UniformMaximumLocalization

/-! The exact worst thresholds for all three finite approximations
eventually lie in one compact interval strictly inside positive energies. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def IsKolmogorovMaximizer (P Q : ProbabilityMeasure ℝ) (x : ℝ) : Prop :=
  |(P:Measure ℝ).real (Ioi x)-(Q:Measure ℝ).real (Ioi x)| = kolmogorovDistance P Q

theorem eventually_kolmogorov_maximizers_in_positive_interval_of_profile
    (p : ℕ) (P : ProbabilityMeasure ℝ) (Q : ℕ → ProbabilityMeasure ℝ)
    {J : ℝ → ℝ} {b c t : ℝ} (hb : b ≠ 0) (hc : 0 < c) (hC : Continuous J)
    (hZero : ∀ x ≤ (0:ℝ), J x = 0) (hT : Tendsto J atTop (𝓝 0)) (ht : 0 < |J t|)
    (hProfile : TendstoUniformly (fun (N : ℕ) x ↦ (N:ℝ)^p*
      ((P:Measure ℝ).real (Ioi x)-(Q N:Measure ℝ).real (Ioi x))) (fun x ↦ b*J (x/c)) atTop) :
    ∃ A B : ℝ, 0 < A ∧ A < B ∧
      ∀ᶠ N in atTop, ∀ x : ℝ, IsKolmogorovMaximizer P (Q N) x → x ∈ Icc A B := by
  let f (x : ℝ) := b*J (x/c)
  have hfC : Continuous f := (hC.comp (continuous_id.div_const c)).const_mul _
  have hfZ (x : ℝ) (hx : x ≤ 0) : f x = 0 := by
    unfold f
    rw [hZero _ (div_nonpos_of_nonpos_of_nonneg hx hc.le),mul_zero]
  have hfT : Tendsto f atTop (𝓝 0) := by
    have hd : Tendsto (fun x : ℝ ↦ x/c) atTop atTop := by
      apply tendsto_atTop.mpr
      intro m
      filter_upwards [eventually_ge_atTop (m*c)] with x hx
      exact (le_div_iff₀ hc).mpr hx
    simpa only [f,Function.comp_def,mul_zero] using (hT.comp hd).const_mul b
  have hfP : 0 < |f (t*c)| := by
    unfold f
    rw [mul_div_cancel_right₀ _ hc.ne',abs_mul]
    exact mul_pos (abs_pos.mpr hb) ht
  obtain ⟨A,B,hA,hB,h⟩ :=
    eventually_maximizers_in_positive_interval_of_tendstoUniformly hProfile hfC.continuousAt hfZ hfT hfP
  refine ⟨A,B,hA,hB,?_⟩
  filter_upwards [h] with N hN x hx
  apply hN x
  intro y
  simp only [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^p)]
  exact mul_le_mul_of_nonneg_left
    ((abs_probability_tail_difference_le_kolmogorovDistance P (Q N) y).trans_eq hx.symm) (by positivity)

theorem cluster_point_of_kolmogorov_maximizers_maximizes_profile
    (p : ℕ) (P : ProbabilityMeasure ℝ) (Q : ℕ → ProbabilityMeasure ℝ)
    {J : ℝ → ℝ} {b c z : ℝ} (hb : b ≠ 0) (hc : 0 < c)
    (hC : ContinuousAt J (z/c))
    (hProfile : TendstoUniformly (fun (N : ℕ) x ↦ (N:ℝ)^p*
      ((P:Measure ℝ).real (Ioi x)-(Q N:Measure ℝ).real (Ioi x))) (fun x ↦ b*J (x/c)) atTop)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 z))
    (hMax : ∀ᶠ n in atTop, IsKolmogorovMaximizer P (Q (s n)) (x n)) :
    ∀ t : ℝ, |J t| ≤ |J (z/c)| := by
  let f (x : ℝ) := b*J (x/c)
  let F (n : ℕ) (x : ℝ) := (s n:ℝ)^p*((P:Measure ℝ).real (Ioi x)-(Q (s n):Measure ℝ).real (Ioi x))
  have hf : ContinuousAt f z := by
    have hDiv : ContinuousAt (fun x : ℝ ↦ x/c) z := (continuous_id.div_const c).continuousAt
    have h := ContinuousAt.comp (f := fun x : ℝ ↦ x/c) (x := z) hC hDiv
    simpa only [f,Function.comp_def] using h.const_mul b
  have hU : TendstoUniformly F f atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    exact hs.eventually (Metric.tendstoUniformly_iff.mp hProfile ε hε)
  have hMax' : ∀ᶠ n in atTop, ∀ y, |F n y| ≤ |F n (x n)| := by
    filter_upwards [hMax] with n hn y
    unfold F
    simp only [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (s n:ℝ)^p)]
    exact mul_le_mul_of_nonneg_left
      ((abs_probability_tail_difference_le_kolmogorovDistance P (Q (s n)) y).trans_eq hn.symm)
      (by positivity)
  have h := limit_is_maximizer_of_tendstoUniformly hU hx hf hMax'
  intro t
  have hT := h (t*c)
  unfold f at hT
  rw [mul_div_cancel_right₀ _ hc.ne',abs_mul,abs_mul] at hT
  by_contra! hbad
  exact hT.not_gt (mul_lt_mul_of_pos_left hbad (abs_pos.mpr hb))

namespace PlanarPoissonSample

set_option maxHeartbeats 2000000 in
theorem eventually_compensated_energy_kolmogorov_maximizers_in_positive_interval :
    ∃ A B : ℝ, 0 < A ∧ A < B ∧ ∀ᶠ N : ℕ in atTop,
      let P := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
      let Q₃ := poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw N
      let Q₅ := poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N
      let Q₇ := poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw N
      (∃ x, IsKolmogorovMaximizer P Q₃ x) ∧ (∃ y, IsKolmogorovMaximizer P Q₅ y) ∧
        (∃ z, IsKolmogorovMaximizer P Q₇ z) ∧
        ∀ t : ℝ, (IsKolmogorovMaximizer P Q₃ t ∨ IsKolmogorovMaximizer P Q₅ t ∨
          IsKolmogorovMaximizer P Q₇ t) → t ∈ Icc A B := by
  obtain ⟨g,D,H,J,hD,hH,hJ,hTail,hJC,hZero,hDT,hHT,hJT,x,y,z,_,_,_,hX,hY,hZ⟩ :=
    exists_compensated_energy_positive_maximizing_thresholds
  obtain ⟨g',D',H',J',hD',hH',hJ',hTail',_,h₃,h₅,h₇⟩ :=
    exists_tendstoUniformly_compensated_energy_tail_profiles
  obtain ⟨he,heD,heH,heJ⟩ := eq_of_tail_density_derivatives hD hH hJ hD' hH' hJ' hTail hTail'
  subst g'
  subst D'
  subst H'
  subst J'
  let P := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  let Q₃ := poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw
  let Q₅ := poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw
  let Q₇ := poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw
  let c := (4/Real.pi)⁻¹
  let a := poissonSwitchVarianceRate/Real.pi^2
  have hc : 0 < c := by unfold c; positivity
  have ha : 0 < a := div_pos poissonSwitchVarianceRate_pos (sq_pos_of_pos Real.pi_pos)
  have hDC : Continuous D := continuous_iff_continuousAt.mpr fun t ↦ (hH t).continuousAt
  have hHC : Continuous H := continuous_iff_continuousAt.mpr fun t ↦ (hJ t).continuousAt
  obtain ⟨A₃,B₃,hA₃,hB₃,hLoc₃⟩ :=
    eventually_kolmogorov_maximizers_in_positive_interval_of_profile 3 P Q₃
      (by exact neg_ne_zero.mpr (by positivity : 0 < a^2/3).ne') hc hDC
      (fun t ht ↦ (hZero t ht).1) hDT hX.1 h₃
  obtain ⟨A₅,B₅,hA₅,hB₅,hLoc₅⟩ :=
    eventually_kolmogorov_maximizers_in_positive_interval_of_profile 5 P Q₅
      (show 4*a^3/15 ≠ 0 by positivity) hc hHC
      (fun t ht ↦ (hZero t ht).2.1) hHT hY.1 h₅
  obtain ⟨A₇,B₇,hA₇,hB₇,hLoc₇⟩ :=
    eventually_kolmogorov_maximizers_in_positive_interval_of_profile 7 P Q₇
      (by exact neg_ne_zero.mpr (by positivity : 0 < 8*a^4/175).ne') hc hJC
      (fun t ht ↦ (hZero t ht).2.2) hJT hZ.1 h₇
  let A := min A₃ (min A₅ A₇)
  let B := max B₃ (max B₅ B₇)
  refine ⟨A,B,lt_min hA₃ (lt_min hA₅ hA₇),
    ((min_le_left _ _).trans_lt hB₃).trans_le (le_max_left _ _),?_⟩
  filter_upwards [eventually_ge_atTop 4,hLoc₃,hLoc₅,hLoc₇] with N hN h3 h5 h7
  obtain ⟨t₃,t₅,t₇,ht₃,ht₅,ht₇⟩ := compensated_energy_kolmogorovDistances_attained hN
  refine ⟨⟨t₃,ht₃⟩,⟨t₅,ht₅⟩,⟨t₇,ht₇⟩,fun t ht ↦ ?_⟩
  rcases ht with ht | ht | ht
  · exact ⟨(min_le_left _ _).trans (h3 t ht).1,(h3 t ht).2.trans (le_max_left _ _)⟩
  · exact ⟨((min_le_right _ _).trans (min_le_left _ _)).trans (h5 t ht).1,
      (h5 t ht).2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  · exact ⟨((min_le_right _ _).trans (min_le_right _ _)).trans (h7 t ht).1,
      (h7 t ht).2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end PlanarPoissonSample

end NHBandPoisson
