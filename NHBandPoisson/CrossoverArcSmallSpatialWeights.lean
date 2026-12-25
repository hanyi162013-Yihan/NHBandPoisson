module

public import NHBandPoisson.CrossoverArcWindingFirstMoment
public import NHBandPoisson.CrossoverArcWeightedClipComparison

/-! A bounded multiplicative error that vanishes in probability in each
sector can be dropped inside a winding sum with a summable weighted
second-moment envelope. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace NHBandPoisson

theorem tendsto_tsum_crossoverArc_small_weight_mul_of_weightedSq
    {X : ℕ→Type} [∀ n,MeasurableSpace (X n)] (μ : ∀ n,ProbabilityMeasure (X n))
    (U Z : ∀ n,ℤ→X n→ℂ) (v : ℕ→ℤ→ℝ) (v₀ g : ℤ→ℝ) (hg : Summable g)
    (hv₀ : ∀ m,0<v₀ m) (hv : ∀ m,Tendsto (fun n ↦ v n m) atTop (𝓝 (v₀ m)))
    (hU : ∀ n m,Measurable (U n m)) (hZ : ∀ n m,Measurable (Z n m))
    (hBound : ∀ᶠ n in atTop,∀ m x,‖Z n m x‖≤1)
    (hGood : ∀ m,∀ η>0,∀ e>0,∀ᶠ n in atTop,∃ S : Set (X n),MeasurableSet S ∧
      (μ n : Measure (X n)).real Sᶜ≤η ∧ ∀ x∈S,‖Z n m x‖≤e)
    {K : ℝ} (hSq : ∀ᶠ n in atTop, ∀ m, 0≤v n m ∧ v n m≤g m ∧
      Integrable (fun x ↦ ‖U n m x‖^2) (μ n : Measure (X n)) ∧
        v n m*(∫ x,‖U n m x‖^2 ∂(μ n : Measure (X n)))≤K*g m) :
    Tendsto (fun n ↦ ∑' m : ℤ,(v n m:ℂ)*∫ x,U n m x*Z n m x ∂(μ n : Measure (X n))) atTop (𝓝 0) := by
  let ν n := (μ n : Measure (X n))
  have hL2 (n) (m) (hi : Integrable (fun x ↦ ‖U n m x‖^2) (ν n)) : MemLp (U n m) 2 (ν n) :=
    (memLp_two_iff_integrable_sq_norm (hU n m).aestronglyMeasurable).mpr hi
  have hlim (m : ℤ) : Tendsto (fun n ↦ ∫ x,U n m x*Z n m x ∂ν n) atTop (𝓝 0) := by
    let q := v₀ m/2
    have hq : 0<q := half_pos (hv₀ m)
    have hh := tendsto_crossoverArcWeightedDeterminantClip_sub_of_good ν (fun n ↦ inferInstanceAs (IsFiniteMeasure (μ n : Measure (X n))))
      (C:=1) zero_le_one (R:=1) zero_lt_one (fun n ↦ (probReal_univ (μ:=ν n)).le)
      (fun n ↦ Z n m) (fun _ _ ↦ (0:ℂ)) (fun n ↦ U n m)
      (fun n ↦ (hZ n m).aestronglyMeasurable) (fun _ ↦ aestronglyMeasurable_const)
      (by simpa only [sub_zero] using hGood m) (K:=K*g m/q) (by
        filter_upwards [hSq,(hv m).eventually (Ioi_mem_nhds (half_lt_self (hv₀ m)))] with n hn hn'
        refine ⟨hL2 n m (hn m).2.2.1,(le_div_iff₀ hq).mpr ?_⟩
        rw [mul_comm _ q]
        exact (mul_le_mul_of_nonneg_right (le_of_lt hn') (integral_nonneg fun _ ↦ sq_nonneg _)).trans (hn m).2.2.2)
    apply hh.congr'
    filter_upwards [hBound] with n hn
    simp only [crossoverArcDeterminantClip_eq_self zero_lt_one (hn m _),
      crossoverArcDeterminantClip_eq_self zero_lt_one (by norm_num : ‖(0:ℂ)‖≤1),sub_zero]
  have hh := tendsto_tsum_of_dominated_convergence (hg.mul_left (1+K))
    (g:=(fun _ : ℤ ↦ (0:ℂ))) (fun m ↦ by
      simpa only [mul_zero] using ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hv m)).mul (hlim m))) (by
      filter_upwards [hSq,hBound] with n hn hb m
      obtain ⟨hv,hg,hi,hub⟩ := hn m
      have hdom := (integrable_const (μ:=ν n) (1:ℝ)).add hi
      have hpt x : ‖U n m x*Z n m x‖≤1+‖U n m x‖^2 := by
        rw [norm_mul]
        apply (mul_le_of_le_one_right (norm_nonneg _) (hb m x)).trans
        nlinarith only [sq_nonneg (‖U n m x‖-1),norm_nonneg (U n m x)]
      have hI := norm_integral_le_of_norm_le hdom (ae_of_all (ν n) hpt)
      change ‖∫ x,U n m x*Z n m x ∂ν n‖≤∫ x,(fun _ : X n ↦ (1:ℝ)) x+‖U n m x‖^2 ∂ν n at hI
      rw [integral_add (integrable_const (1:ℝ)) hi,integral_const,probReal_univ,one_smul] at hI
      simp only [Function.comp_apply]
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hv]
      exact (mul_le_mul_of_nonneg_left hI hv).trans (by rw [mul_add,mul_one,add_mul,one_mul]; exact add_le_add hg hub))
  simpa only [tsum_zero,Function.comp_apply,ν] using hh

end NHBandPoisson
