module

public import NHBandPoisson.BoundedTestVariation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Total variation convergence of the count laws together with
convergence of their first moments prevents a rare event from
carrying a positive fraction of the expected count. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology

namespace NHBandPoisson

theorem tendsto_integral_bounded_test_of_eventVariation
    (μ : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (μ n)] (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hVar : TendstoUniformly (fun n S ↦ (μ n).real S) (fun S ↦ ν.real S) atTop)
    {g : ℕ → ℝ} {K : ℝ} (hK : 0<K) (h₀ : ∀ k,0≤g k) (h₁ : ∀ k,g k≤K) :
    Tendsto (fun n ↦ ∫ k,g k ∂μ n) atTop (𝓝 (∫ k,g k ∂ν)) := by
  let f (k : ℕ) := g k/K
  have hF : Measurable f := Measurable.of_discrete
  have hF₀ k : 0≤f k := div_nonneg (h₀ k) hK.le
  have hF₁ k : f k≤1 := (div_le_iff₀ hK).mpr (by simpa only [one_mul] using h₁ k)
  have hEq (m : Measure ℕ) : (∫ k,g k ∂m)=K*(∫ k,f k ∂m) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun k ↦ (mul_div_cancel₀ _ hK.ne').symm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/(2*K)
  have hη : 0<η := by unfold η; positivity
  filter_upwards [Metric.tendstoUniformly_iff.mp hVar η hη] with n hn
  have hS (S : Set ℕ) : |(μ n).real S-ν.real S|≤η := by
    have h := hn S
    rw [dist_comm,Real.dist_eq] at h
    exact h.le
  have hB := abs_integral_unitInterval_sub_le_of_eventVariation (μ n) ν hF hF₀ hF₁
    (fun S _ ↦ hS S)
  rw [Real.dist_eq,hEq (μ n),hEq ν,← mul_sub,abs_mul,abs_of_nonneg hK.le]
  calc
    _≤K*η := mul_le_mul_of_nonneg_left hB hK.le
    _=ε/2 := by unfold η; field_simp
    _<ε := by linarith

set_option maxHeartbeats 1800000 in
theorem tendsto_setIntegral_count_of_rare_events
    {Ω : ℕ → Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    (K : ∀ n,Ω n → ℕ) (hK : ∀ n,Measurable (K n))
    (hInt : ∀ n,Integrable (fun x ↦ (K n x:ℝ)) (μ n))
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hνInt : Integrable (fun k : ℕ ↦ (k:ℝ)) ν)
    (hVar : TendstoUniformly (fun n S ↦ ((μ n).map (K n)).real S) (fun S ↦ ν.real S) atTop)
    (hMean : Tendsto (fun n ↦ ∫ x,(K n x:ℝ) ∂μ n) atTop (𝓝 (∫ k,(k:ℝ) ∂ν)))
    (E : ∀ n,Set (Ω n)) (hE : Tendsto (fun n ↦ (μ n).real (E n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x in E n,(K n x:ℝ) ∂μ n) atTop (𝓝 0) := by
  let g (M k : ℕ) : ℝ := min (k:ℝ) (M:ℝ)
  have hG₀ (M k : ℕ) : 0≤g M k := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hG₁ (M k : ℕ) : g M k≤(M:ℝ) := min_le_right _ _
  have hGk (M k : ℕ) : g M k≤(k:ℝ) := min_le_left _ _
  have hApprox : Tendsto (fun M ↦ ∫ k,g M k ∂ν) atTop (𝓝 (∫ k,(k:ℝ) ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun k : ℕ ↦ (k:ℝ))
      (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) hνInt
    · intro M
      exact ae_of_all _ fun k ↦ by rw [Real.norm_of_nonneg (hG₀ M k)]; exact hGk M k
    · apply ae_of_all
      intro k
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop k] with M h
      exact (min_eq_left (by exact_mod_cast h : (k:ℝ)≤M)).symm
  have hGap : Tendsto (fun M ↦ (∫ k,(k:ℝ) ∂ν)-(∫ k,g M k ∂ν)) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x:=∫ k,(k:ℝ) ∂ν)).sub hApprox
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := ((tendsto_order.mp hGap).2 (ε/3) (by positivity)).exists
  let ρ n := (μ n).map (K n)
  let : ∀ n,IsProbabilityMeasure (ρ n) :=
    fun n ↦ (Measure.isProbabilityMeasure_map_iff (hK n).aemeasurable).mpr inferInstance
  have hTruncate := tendsto_integral_bounded_test_of_eventVariation ρ ν hVar
    (K:=(M:ℝ)+1) (by positivity) (hG₀ M) (fun k ↦ (hG₁ M k).trans (le_add_of_nonneg_right zero_le_one))
  have hTr : Tendsto (fun n ↦ ∫ x,g M (K n x) ∂μ n) atTop (𝓝 (∫ k,g M k ∂ν)) := by
    have hm n : (∫ k,g M k ∂ρ n)=∫ x,g M (K n x) ∂μ n :=
      integral_map (hK n).aemeasurable Measurable.of_discrete.aestronglyMeasurable
    simpa only [hm] using hTruncate
  have hR := hMean.sub hTr
  have hSmall := (tendsto_order.mp hR).2 (ε/3) hM
  have hEvt : Tendsto (fun n ↦ (M:ℝ)*(μ n).real (E n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hE.const_mul (M:ℝ)
  filter_upwards [hSmall,(tendsto_order.mp hEvt).2 (ε/3) (by positivity)] with n hn hne
  let f (x : Ω n) := (K n x:ℝ)
  let q (x : Ω n) := g M (K n x)
  have hMeas : Measurable q := (Measurable.of_discrete (f:=g M)).comp (hK n)
  have hQ : Integrable q (μ n) := by
    apply Integrable.of_bound hMeas.aestronglyMeasurable (M:ℝ)
    exact ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hG₀ M (K n x))]; exact hG₁ M _
  have hF : Integrable f (μ n) := hInt n
  have hDiff : Integrable (fun x ↦ f x-q x) (μ n) := hF.sub hQ
  have h₀ : 0≤∫ x in E n,f x ∂μ n := integral_nonneg (fun _ ↦ Nat.cast_nonneg _)
  have hBound : (∫ x in E n,f x ∂μ n)≤
      (M:ℝ)*(μ n).real (E n)+((∫ x,f x ∂μ n)-(∫ x,q x ∂μ n)) := by
    have hq : (∫ x in E n,q x ∂μ n)≤(M:ℝ)*(μ n).real (E n) := by
      have hI : Integrable q ((μ n).restrict (E n)) := hQ.mono_measure Measure.restrict_le_self
      have h := integral_mono hI (integrable_const (M:ℝ)) (fun x ↦ hG₁ M (K n x))
      rw [setIntegral_const,smul_eq_mul,mul_comm] at h
      exact h
    have hd : (∫ x in E n,f x-q x ∂μ n)≤∫ x,f x-q x ∂μ n :=
      integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ fun x ↦ sub_nonneg.mpr (hGk M (K n x))) hDiff
    rw [integral_sub (hF.mono_measure Measure.restrict_le_self) (hQ.mono_measure Measure.restrict_le_self),
      integral_sub hF hQ] at hd
    linarith only [hq,hd]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg h₀]
  exact hBound.trans_lt (by linarith only [hn,hne,hε])

end NHBandPoisson
