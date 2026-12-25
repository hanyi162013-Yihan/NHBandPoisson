module

public import NHBandPoisson.FactorialWindowVariation

/-! Lemma 17.3 of the crossover argument. Fixed-order density
convergence and one exponential count moment of the reference law
give total variation convergence on a window. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace NHBandPoisson

private theorem two_pow_mul_choose_le_three_pow (n m : ℕ) :
    (2:ℝ)^m*(n.choose m:ℝ)≤3^n := by
  by_cases h : m≤n
  · rw [show (3:ℝ)=2+1 by norm_num,add_pow]
    have hTerm := Finset.single_le_sum
      (f:=fun j ↦ (2:ℝ)^j*1^(n-j)*(n.choose j:ℝ))
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simpa only [one_pow,mul_one] using hTerm
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h),Nat.cast_zero,mul_zero]
    positivity

theorem tendsto_factorialThinningTail_of_integrable_count {ν : Measure WindowConfigurationState}
    {σ : Measure ℂ} {s : (j : ℕ) → (Fin j → ℂ) → ℝ}
    (hS : HasWindowFactorialDensities ν σ s)
    (hExp : Integrable (fun p : WindowConfigurationState ↦ (3:ℝ)^p.1) ν) :
    Tendsto (fun m : ℕ ↦ (2:ℝ)^m*(∫ x, s m x ∂windowTupleMeasure σ m)/m.factorial) atTop (𝓝 0) := by
  let f (m : ℕ) (p : WindowConfigurationState) := (2:ℝ)^m*(p.1.choose m:ℝ)
  have hMeas (m : ℕ) : AEStronglyMeasurable (f m) ν :=
    ((measurable_of_countable (fun n : ℕ ↦ (2:ℝ)^m*(n.choose m:ℝ))).comp
      measurable_fst).aestronglyMeasurable
  have hDom (m : ℕ) : ∀ᵐ p ∂ν, ‖f m p‖≤(3:ℝ)^p.1 := by
    refine ae_of_all _ fun p ↦ ?_
    unfold f
    rw [Real.norm_of_nonneg (by positivity)]
    exact two_pow_mul_choose_le_three_pow p.1 m
  have hPt : ∀ᵐ p ∂ν, Tendsto (fun m ↦ f m p) atTop (𝓝 (0:ℝ)) := by
    refine ae_of_all _ fun p ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop p.1] with m hm
    simp only [f,Nat.choose_eq_zero_of_lt hm,Nat.cast_zero,mul_zero]
  have hLim : Tendsto (fun m ↦ ∫ p, f m p ∂ν) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence _ hMeas hExp hDom hPt)
  refine hLim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [show (∫ p, f m p ∂ν)=(2:ℝ)^m*(∫ p : WindowConfigurationState, (p.1.choose m:ℝ) ∂ν) by
    unfold f
    rw [integral_const_mul],(hS m hm).integral_choose.2,mul_div_assoc]

theorem eventually_crossoverWindowVariation_of_factorialDensities
    (σ : Measure ℂ) (μ : ℕ → Measure WindowConfigurationState)
    [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure WindowConfigurationState) [IsProbabilityMeasure ν]
    (r : ℕ → (j : ℕ) → (Fin j → ℂ) → ℝ)
    (s : (j : ℕ) → (Fin j → ℂ) → ℝ)
    (hR : ∀ j : ℕ, 0<j → ∀ᶠ n in atTop, HasWindowFactorialDensityAt (μ n) σ j (r n j))
    (hS : HasWindowFactorialDensities ν σ s)
    (hL1 : ∀ j : ℕ, 0<j → Tendsto
      (fun n ↦ ∫ x, |r n j x-s j x| ∂windowTupleMeasure σ j) atTop (𝓝 0))
    (hCount : Integrable (fun p : WindowConfigurationState ↦ (3:ℝ)^p.1) ν)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop, ∀ E : Set PlanarVagueMeasure, MeasurableSet E →
      |((μ n).map FinitePlanarPoisson.configuration).real E-
        (ν.map FinitePlanarPoisson.configuration).real E|<ε := by
  have hTail := (tendsto_factorialThinningTail_of_integrable_count hS hCount).eventually
    (gt_mem_nhds (half_pos hε))
  obtain ⟨m,hm,htail⟩ := ((eventually_gt_atTop (0:ℕ)).and hTail).exists
  let η := (ε/2)/(m+1:ℝ)
  have hη : 0<η := by unfold η; positivity
  have hD : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (m+1), 0<j →
      HasWindowFactorialDensityAt (μ n) σ j (r n j) := by
    apply (Finset.range (m+1)).eventually_all.mpr
    intro j _
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact Eventually.of_forall fun _ hj ↦ (Nat.lt_irrefl 0 hj).elim
    · exact (hR j hj).mono fun _ hn _ ↦ hn
  have hEach : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (m+1), factorialThinningDefect σ (r n) s j≤η := by
    apply (Finset.range (m+1)).eventually_all.mpr
    intro j _
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact Eventually.of_forall fun _ ↦ by simpa [factorialThinningDefect] using hη.le
    let C : ℝ := 2^(j-1)/(j.factorial:ℝ)
    have hC : 0<C := by unfold C; positivity
    filter_upwards [(hL1 j hj).eventually (gt_mem_nhds (div_pos hη hC))] with n hn
    have h := mul_le_mul_of_nonneg_left hn.le hC.le
    rw [show C*(η/C)=η by field_simp [hC.ne']] at h
    rw [factorialThinningDefect,ite_eq_right hj.ne',← div_mul_eq_mul_div]
    exact h
  filter_upwards [hD,hEach] with n hd hh E hE
  have hSum : (∑ j ∈ Finset.range (m+1), factorialThinningDefect σ (r n) s j)≤ε/2 := by
    calc
      _ ≤ ∑ _ ∈ Finset.range (m+1), η := Finset.sum_le_sum hh
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        unfold η
        push_cast
        field_simp
  have h := abs_windowConfigurationProbability_sub_le_factorialThinning
    (fun j hj hjm ↦ hd j (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm)) hj)
    (fun j hj _ ↦ hS j hj) hm hE
  linarith only [h,hSum,htail]

end NHBandPoisson
