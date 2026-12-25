module

public import NHBandPoisson.IndependentBoundedAverages
public import Mathlib.Analysis.PSeries

/-! With independent bounded observations the empirical fluctuations have
an eventual almost-sure bound of order √(log n / n). -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω]

def empiricalFluctuationRadius (n : ℕ) : ℝ :=
  Real.sqrt (Real.log (n:ℝ)/(n:ℝ))

theorem measureReal_centeredAverage_fluctuationRadius_le
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hX : ∀ i,Measurable (X i)) (hIn : ∀ i ω,X i ω∈Icc (0:ℝ) 1)
    (hInd : iIndepFun X μ) {n : ℕ} (hn : 2≤n) :
    μ.real {ω | empiricalFluctuationRadius n≤|centeredAverage μ X n ω|} ≤
      2*((n:ℝ)^2)⁻¹ := by
  have hn₁ : 1<(n:ℝ) := by exact_mod_cast (Nat.lt_of_succ_le hn)
  have hn₀ : 0<(n:ℝ) := zero_lt_one.trans hn₁
  have hLog := div_pos (Real.log_pos hn₁) hn₀
  have hRad : 0<empiricalFluctuationRadius n := Real.sqrt_pos_of_pos hLog
  refine (measureReal_centeredAverage_abs_ge_le μ X hX hIn hInd hRad n).trans_eq ?_
  congr 1
  unfold empiricalFluctuationRadius
  rw [Real.sq_sqrt hLog.le,← Real.exp_nat_mul]
  have hExp : (n:ℝ)*(-2*(Real.log (n:ℝ)/(n:ℝ)))= -((2:ℕ):ℝ)*Real.log (n:ℝ) := by
    push_cast
    field_simp
  rw [hExp,neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log hn₀]

theorem ae_eventually_abs_centeredAverage_le_fluctuationRadius
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hX : ∀ i,Measurable (X i)) (hIn : ∀ i ω,X i ω∈Icc (0:ℝ) 1)
    (hInd : iIndepFun X μ) :
    ∀ᵐ ω ∂μ,∀ᶠ n in atTop,|centeredAverage μ X n ω|≤empiricalFluctuationRadius n := by
  let E n := {ω | 2≤n ∧ empiricalFluctuationRadius n≤|centeredAverage μ X n ω|}
  let b (n : ℕ) : ℝ := 2*((n:ℝ)^2)⁻¹
  have hSum : Summable b :=
    (Real.summable_nat_pow_inv.mpr (show 1<2 by decide)).mul_left 2
  have hLe n : μ (E n)≤ENNReal.ofReal (b n) := by
    by_cases hn : 2≤n
    · have h := measureReal_centeredAverage_fluctuationRadius_le μ X hX hIn hInd hn
      have hE : E n={ω | empiricalFluctuationRadius n≤|centeredAverage μ X n ω|} := by
        ext ω
        simp [E,hn]
      rw [← hE] at h
      simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
        (ENNReal.ofReal_le_ofReal h)
    · have hE : E n=∅ := by ext ω; simp [E,hn]
      rw [hE,measure_empty]
      exact zero_le
  have hFin : (∑' n,μ (E n))≠∞ :=
    ne_top_of_le_ne_top hSum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hLe)
  filter_upwards [ae_eventually_notMem hFin] with ω hω
  filter_upwards [hω,eventually_ge_atTop 2] with n hn h₂
  exact (lt_of_not_ge (fun hh ↦ hn ⟨h₂,hh⟩)).le

theorem ae_eventually_abs_empiricalMean_sub_model_le
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ→Ω→ℝ)
    (hX : ∀ i,Measurable (X i)) (hIn : ∀ i ω,X i ω∈Icc (0:ℝ) 1)
    (hInd : iIndepFun X μ) (m d : ℕ→ℝ)
    (hBias : ∀ i,|(∫ ω,X i ω ∂μ)-m i|≤d i) :
    ∀ᵐ ω ∂μ,∀ᶠ n in atTop,
      |(∑ i∈Finset.range n,X i ω)/(n:ℝ)-(∑ i∈Finset.range n,m i)/(n:ℝ)|≤
        empiricalFluctuationRadius n+(∑ i∈Finset.range n,d i)/(n:ℝ) := by
  filter_upwards [ae_eventually_abs_centeredAverage_le_fluctuationRadius μ X hX hIn hInd] with ω hω
  filter_upwards [hω] with n hn
  let C := (∑ i∈Finset.range n,(∫ ξ,X i ξ ∂μ))/(n:ℝ)
  have hC : (∑ i∈Finset.range n,X i ω)/(n:ℝ)-C=centeredAverage μ X n ω := by
    unfold C centeredAverage
    rw [Finset.sum_sub_distrib,sub_div]
  have hD : |C-(∑ i∈Finset.range n,m i)/(n:ℝ)|≤(∑ i∈Finset.range n,d i)/(n:ℝ) := by
    unfold C
    rw [← sub_div,abs_div,abs_of_nonneg (show 0≤(n:ℝ) from Nat.cast_nonneg n),← Finset.sum_sub_distrib]
    exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hBias i)) (Nat.cast_nonneg n)
  exact (abs_sub_le _ C _).trans (add_le_add (hC ▸ hn) hD)

theorem ae_eventually_abs_empiricalMean_sub_model_le_of_eventually
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ→Ω→ℝ)
    (hX : ∀ i,Measurable (X i)) (hIn : ∀ i ω,X i ω∈Icc (0:ℝ) 1)
    (hInd : iIndepFun X μ) (m d : ℕ→ℝ) (hm : ∀ i,m i∈Icc (0:ℝ) 1)
    (hd : ∀ i,0≤d i) (hBias : ∀ᶠ i in atTop,|(∫ ω,X i ω ∂μ)-m i|≤d i) :
    ∃ J : ℕ,∀ᵐ ω ∂μ,∀ᶠ n in atTop,
      |(∑ i∈Finset.range n,X i ω)/(n:ℝ)-(∑ i∈Finset.range n,m i)/(n:ℝ)|≤
        empiricalFluctuationRadius n+((J:ℝ)+∑ i∈Finset.range n,d i)/(n:ℝ) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hBias
  let e (i : ℕ) : ℝ := if i<J then 1 else 0
  have hErr i : |(∫ ω,X i ω ∂μ)-m i|≤d i+e i := by
    by_cases hi : i<J
    · have hInt : Integrable (X i) μ := Integrable.of_bound (hX i).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hIn i ω).1]; exact (hIn i ω).2)
      have hMean₁ : (∫ ω,X i ω ∂μ)≤1 := by
        simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using
          integral_mono hInt (integrable_const (1:ℝ)) (fun ω ↦ (hIn i ω).2)
      have hMean₀ : 0≤∫ ω,X i ω ∂μ := integral_nonneg fun ω ↦ (hIn i ω).1
      simp only [e,if_pos hi,abs_le]
      exact ⟨by linarith only [hm i |>.2,hMean₀,hd i],by linarith only [hm i |>.1,hMean₁,hd i]⟩
    · simpa only [e,if_neg hi,add_zero] using hJ i (le_of_not_gt hi)
  refine ⟨J,?_⟩
  filter_upwards [ae_eventually_abs_empiricalMean_sub_model_le μ X hX hIn hInd m
    (fun i ↦ d i+e i) hErr] with ω hω
  filter_upwards [hω] with n hn
  have hCount : (∑ i∈Finset.range n,e i)≤(J:ℝ) := by
    unfold e
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    have hCard := Finset.card_le_card (show (Finset.range n).filter (fun i ↦ i<J)⊆Finset.range J from
      fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    rw [Finset.card_range] at hCard
    exact_mod_cast hCard
  refine hn.trans (add_le_add_right (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)) _)
  rw [Finset.sum_add_distrib,add_comm (J:ℝ)]
  exact add_le_add_right hCount _

end NHBandPoisson
