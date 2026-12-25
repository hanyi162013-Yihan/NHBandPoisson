module

public import NHBandPoisson.CrossoverWindowThinningCauchy

/-! Two sequences with a common limiting factorial hierarchy have the
same asymptotic window law when one sequence has an exponential count bound. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_tvDist_windowConfiguration_of_common_factorialLimits
    (σ : Measure ℂ) (μ ν : ℕ→Measure WindowConfigurationState)
    [∀ n,IsProbabilityMeasure (μ n)] [∀ n,IsProbabilityMeasure (ν n)]
    (r s : ℕ→(j : ℕ)→(Fin j→ℂ)→ℝ) (q : (j : ℕ)→(Fin j→ℂ)→ℝ)
    (hR : ∀ j>0,∀ᶠ n in atTop,HasWindowFactorialDensityAt (μ n) σ j (r n j))
    (hS : ∀ j>0,∀ᶠ n in atTop,HasWindowFactorialDensityAt (ν n) σ j (s n j))
    (hQ : ∀ j>0,Integrable (q j) (windowTupleMeasure σ j))
    (hR₁ : ∀ j>0,Tendsto (fun n ↦ ∫ x,|r n j x-q j x| ∂windowTupleMeasure σ j) atTop (𝓝 0))
    (hS₁ : ∀ j>0,Tendsto (fun n ↦ ∫ x,|s n j x-q j x| ∂windowTupleMeasure σ j) atTop (𝓝 0))
    {C : ℝ} (hCount : ∀ n,Integrable (fun p : WindowConfigurationState ↦ (5:ℝ)^p.1) (ν n) ∧
      (∫ p : WindowConfigurationState,(5:ℝ)^p.1 ∂ν n)≤C) :
    Tendsto (fun n ↦ tvDist ((μ n).map FinitePlanarPoisson.configuration)
      ((ν n).map FinitePlanarPoisson.configuration)) atTop (𝓝 0) := by
  let P n := (μ n).map FinitePlanarPoisson.configuration
  let Q n := (ν n).map FinitePlanarPoisson.configuration
  let : ∀ n,IsProbabilityMeasure (P n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff FinitePlanarPoisson.continuous_configuration.measurable.aemeasurable).mpr inferInstance
  let : ∀ n,IsProbabilityMeasure (Q n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff FinitePlanarPoisson.continuous_configuration.measurable.aemeasurable).mpr inferInstance
  have hDef (j : ℕ) : Tendsto (fun n ↦ factorialThinningDefect σ (r n) (s n) j) atTop (𝓝 0) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [factorialThinningDefect]
    have hL : Tendsto (fun n ↦ ∫ x,|r n j x-s n j x| ∂windowTupleMeasure σ j) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [add_zero] using (hR₁ j hj).add (hS₁ j hj)) (.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
      filter_upwards [hR j hj,hS j hj] with n hn hs
      have hI := hn.integrable_density
      have hJ := hs.integrable_density
      have hK := hQ j hj
      change (∫ x,|(r n j-s n j) x| ∂windowTupleMeasure σ j)≤
        (∫ x,|(r n j-q j) x| ∂windowTupleMeasure σ j)+(∫ x,|(s n j-q j) x| ∂windowTupleMeasure σ j)
      rw [← integral_add (hI.sub hK).abs (hJ.sub hK).abs]
      refine integral_mono (hI.sub hJ).abs ((hI.sub hK).abs.add (hJ.sub hK).abs) fun x ↦ ?_
      change |r n j x-s n j x|≤|r n j x-q j x|+|s n j x-q j x|
      exact (abs_sub_le _ _ _).trans_eq (by rw [abs_sub_comm (q j x)])
    simpa only [factorialThinningDefect,ite_eq_right hj.ne',mul_zero,zero_div] using
      (hL.const_mul ((2:ℝ)^(j-1))).div_const (j.factorial:ℝ)
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hDecay := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(2:ℝ)⁻¹ by norm_num)
    (show (2:ℝ)⁻¹<1 by norm_num)).mul_const C
  rw [zero_mul] at hDecay
  obtain ⟨m,hm,hTail⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hDecay.eventually_lt_const (show 0<ε/8 by positivity))).exists
  have hEventually (t : ℕ→(j : ℕ)→(Fin j→ℂ)→ℝ) (ρ : ℕ→Measure WindowConfigurationState)
      (h : ∀ j>0,∀ᶠ n in atTop,HasWindowFactorialDensityAt (ρ n) σ j (t n j)) :
      ∀ᶠ n in atTop,∀ j,0<j→j≤m→HasWindowFactorialDensityAt (ρ n) σ j (t n j) := by
    have h' : ∀ᶠ n in atTop,∀ j ∈ Finset.range (m+1),0<j→HasWindowFactorialDensityAt (ρ n) σ j (t n j) := by
      apply (Finset.range (m+1)).eventually_all.mpr
      intro j _
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact .of_forall fun _ h₀ ↦ False.elim ((lt_irrefl _) h₀)
      · exact (h j hj).mono fun _ hn _ ↦ hn
    exact h'.mono fun _ hn j hj hjm ↦ hn j (Finset.mem_range.2 (Nat.lt_succ_of_le hjm)) hj
  have hSum := tendsto_finsetSum (Finset.range (m+1)) (fun j _ ↦ hDef j)
  simp only [Finset.sum_const_zero] at hSum
  filter_upwards [hEventually r μ hR,hEventually s ν hS,
    hSum.eventually_lt_const (show 0<ε/8 by positivity)] with n hn hs hSmall
  have hTV : tvDist (P n) (Q n)≤2*(ε/4) := by
    refine tvDist_le_two_mul_of_forall_probReal_sub_le (P n) (Q n) fun E hE ↦ ?_
    have h := abs_windowConfigurationProbability_sub_le_factorialThinning hn hs hm hE
    have hT := (factorialThinningTail_le_of_powCount (hs m hm le_rfl) (hCount n).1).trans
      (mul_le_mul_of_nonneg_left (hCount n).2 (by positivity))
    change |(P n).real E-(Q n).real E|≤ε/4
    linarith
  change dist (tvDist (P n) (Q n)) 0<ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg tvDist_nonneg]
  linarith

end NHBandPoisson
