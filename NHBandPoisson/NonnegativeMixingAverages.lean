module

public import NHBandPoisson.PoissonSwitchStrongLawNat

/-! A nonnegative sequence of observations with a common mean
and a summable covariance bound satisfies an almost-sure average law. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Topology ProbabilityTheory ENNReal

namespace NHBandPoisson

def partialObservationSum {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (p : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, X j p

theorem memLp_partialObservationSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ j, MemLp (X j) 2 μ) (n : ℕ) :
    MemLp (partialObservationSum X n) 2 μ := by
  convert memLp_finsetSum' (Finset.range n) (fun j _ ↦ hX j) using 1
  funext p
  simp [partialObservationSum]

theorem variance_finsetObservationSum_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : ∀ j, MemLp (X j) 2 μ)
    {g : ℤ → ℝ} (hg : Summable g) (hG : ∀ j, 0 ≤ g j)
    (hCov : ∀ i j, |cov[X i,X j;μ]| ≤ g ((i:ℤ)-(j:ℤ))) (s : Finset ℕ) :
    Var[fun p ↦ ∑ j ∈ s, X j p;μ] ≤ (s.card:ℝ)*(∑' j, g j) := by
  have hRow (i : ℕ) : ∑ j ∈ s, g ((i:ℤ)-(j:ℤ)) ≤ ∑' j, g j := by
    classical
    let f (j : ℕ) := (i:ℤ)-(j:ℤ)
    have hf : Injective f := by
      intro j k h
      change (i:ℤ)-(j:ℤ) = (i:ℤ)-(k:ℤ) at h
      exact_mod_cast sub_right_inj.mp h
    change (∑ j ∈ s, g (f j)) ≤ _
    rw [← Finset.sum_image (f := g) hf.injOn]
    exact hg.sum_le_tsum _ (fun j _ ↦ hG j)
  have hLp : MemLp (fun p ↦ ∑ j ∈ s, X j p) 2 μ := by
    convert memLp_finsetSum' s (fun j _ ↦ hX j) using 1
    funext p
    simp only [Finset.sum_apply]
  rw [← covariance_self hLp.aemeasurable]
  rw [covariance_fun_sum_fun_sum' (fun (i : ℕ) _ ↦ hX i) (fun (j : ℕ) _ ↦ hX j)]
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, g ((i:ℤ)-(j:ℤ)) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans (hCov i j)
    _ ≤ ∑ i ∈ s, ∑' j, g j := Finset.sum_le_sum fun i _ ↦ hRow i
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]

theorem variance_partialObservationSum_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : ∀ j, MemLp (X j) 2 μ)
    {g : ℤ → ℝ} (hg : Summable g) (hG : ∀ j, 0 ≤ g j)
    (hCov : ∀ i j, |cov[X i,X j;μ]| ≤ g ((i:ℤ)-(j:ℤ))) (n : ℕ) :
    Var[partialObservationSum X n;μ] ≤ (n:ℝ)*(∑' j, g j) := by
  change Var[fun p ↦ ∑ j ∈ Finset.range n, X j p;μ] ≤ _
  simpa only [Finset.card_range] using
    variance_finsetObservationSum_le μ hX hg hG hCov (Finset.range n)

theorem real_average_deviation_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {n : ℕ} (hn : 0 < n) {m C ε : ℝ} (hE : (∫ p, X p ∂μ) = (n:ℝ)*m)
    (hV : Var[X;μ] ≤ (n:ℝ)*C) (hε : 0 < ε) :
    μ.real {p | ε ≤ |X p/(n:ℝ)-m|} ≤ C/((n:ℝ)*ε^2) := by
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  have hCheb := meas_ge_le_variance_div_sq (c := (n:ℝ)*ε) hX (mul_pos hN hε)
  rw [hE] at hCheb
  have he (p : Ω) : (n:ℝ)*(X p/(n:ℝ)-m) = X p-(n:ℝ)*m := by
    field_simp [hN.ne']
  have hSub : {p | ε ≤ |X p/(n:ℝ)-m|} ⊆
      {p | (n:ℝ)*ε ≤ |X p-(n:ℝ)*m|} := by
    intro p hp
    change (n:ℝ)*ε ≤ _
    rw [← he,abs_mul,abs_of_pos hN]
    exact mul_le_mul_of_nonneg_left hp hN.le
  have hP := (measure_mono (μ := μ) hSub).trans hCheb
  refine (ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hP).trans ?_
  calc
    _ ≤ ((n:ℝ)*C)/((n:ℝ)*ε)^2 := div_le_div_of_nonneg_right hV (sq_nonneg _)
    _ = _ := by field_simp [hN.ne',hε.ne']

set_option maxHeartbeats 14000000 in
theorem ae_tendsto_nonnegative_averages_of_summable_covariance
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : ∀ j, MemLp (X j) 2 μ)
    (hN : ∀ j, ∀ᵐ p ∂μ, 0 ≤ X j p) {m : ℝ}
    (hE : ∀ j, (∫ p, X j p ∂μ) = m)
    {g : ℤ → ℝ} (hg : Summable g) (hG : ∀ j, 0 ≤ g j)
    (hCov : ∀ i j, |cov[X i,X j;μ]| ≤ g ((i:ℤ)-(j:ℤ))) :
    ∀ᵐ p ∂μ, Tendsto (fun n ↦ partialObservationSum X n p/(n:ℝ)) atTop (𝓝 m) := by
  let C := ∑' j, g j
  let s (k : ℕ) := (k+1)^2
  have hMean (n : ℕ) : (∫ p, partialObservationSum X n p ∂μ) = (n:ℝ)*m := by
    unfold partialObservationSum
    rw [integral_finsetSum (Finset.range n) (fun j _ ↦ (hX j).integrable (by norm_num))]
    simp only [hE,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hPos (k : ℕ) : 0 < s k := by dsimp [s]; positivity
  have hErr (ε : ℝ) (hε : 0 < ε) : ∀ᵐ p ∂μ, ∀ᶠ k in atTop,
      |partialObservationSum X (s k) p/(s k:ℝ)-m| < ε := by
    let b (k : ℕ) := (C/ε^2)*(1/((k+1:ℕ):ℝ)^2)
    have hBase : Summable (fun k : ℕ ↦ 1/(k:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hB : Summable b := ((summable_nat_add_iff 1).mpr hBase).mul_left _
    have hBound (k : ℕ) : μ.real {p | ε ≤ |partialObservationSum X (s k) p/(s k:ℝ)-m|} ≤ b k := by
      refine (real_average_deviation_le μ (memLp_partialObservationSum hX (s k)) (hPos k) (hMean (s k))
        (variance_partialObservationSum_le μ hX hg hG hCov (s k)) hε).trans_eq ?_
      simp only [s,b,Nat.cast_pow]
      ring
    filter_upwards [ae_eventually_notMem_of_summable_measureReal_bound μ hB (Eventually.of_forall hBound)] with p hp
    exact hp.mono fun _ h ↦ lt_of_not_ge h
  have hGrid := ae_all_iff.mpr fun j : ℕ ↦ hErr (1/((j:ℝ)+1)) (by positivity)
  filter_upwards [hGrid,ae_all_iff.mpr hN] with p hp hpN
  have hAlong : Tendsto (fun k ↦ partialObservationSum X (s k) p/(s k:ℝ)) atTop (𝓝 m) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
    filter_upwards [hp j] with k hk
    rw [Real.dist_eq]
    exact hk.trans hj
  have hMono : Monotone (fun n ↦ partialObservationSum X n p) :=
    fun _ _ h ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun j _ _ ↦ hpN j)
  have hS : Tendsto s atTop atTop :=
    (tendsto_pow_atTop (n := 2) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hRatio : Tendsto (fun k ↦ (s k:ℝ)/(s (k+1):ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_nat_div_succ.comp (tendsto_add_atTop_nat 1)).pow 2
    rw [one_pow] at h
    refine h.congr fun k ↦ ?_
    simp only [s,Function.comp_apply,Nat.cast_pow,Nat.cast_add,Nat.cast_one,div_pow]
  exact tendsto_natCount_div_of_subsequence hMono (fun _ ↦ Finset.sum_nonneg (fun j _ ↦ hpN j))
    (fun _ _ h ↦ pow_le_pow_left₀ (Nat.zero_le _) (Nat.add_le_add_right h 1) 2)
    hPos hS hAlong hRatio

end NHBandPoisson
