module

public import NHBandPoisson.CrossoverBulkHardReferenceMoments
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Uniform fourth moments and tight exterior frame heights give
arbitrarily small clipping error scales. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem exists_crossoverBulkClippingErrorScales
    {K H M : ℝ≥0∞} (hK : K≠⊤) (hH : H≠⊤) (hM : M≠⊤) {ε : ℝ} (hε : 0<ε) :
    ∃ e r : ℝ,0<e ∧ 0<r ∧
      (K^(1/2:ℝ)*M^(1/2:ℝ))^(1/2:ℝ)*
        ((ENNReal.ofReal (Real.exp (-r))*H)^(1/2:ℝ)*M^(1/2:ℝ))^(1/2:ℝ)+
        (K^(1/2:ℝ)*H^(1/2:ℝ))^(1/2:ℝ)*(ENNReal.ofReal e)^(1/2:ℝ)≤ENNReal.ofReal ε := by
  let K₁ := (K^(1/2:ℝ)*M^(1/2:ℝ))^(1/2:ℝ)
  let M₁ := M^(1/2:ℝ)
  let H₁ := (K^(1/2:ℝ)*H^(1/2:ℝ))^(1/2:ℝ)
  have hExp : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (Real.exp (-r))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have hK₁ : K₁≠⊤ := by
    unfold K₁
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM))
  have hM₁ : M₁≠⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM
  have hH₁ : H₁≠⊤ := by
    unfold H₁
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hH))
  have hExp' : Tendsto (fun r : ℝ ↦ K₁*((ENNReal.ofReal (Real.exp (-r))*H)^(1/2:ℝ)*M₁)^(1/2:ℝ))
      atTop (𝓝 0) := by
    have h₁ := ENNReal.Tendsto.mul_const hExp (Or.inr hH)
    rw [zero_mul] at h₁
    have h₂ := h₁.ennrpow_const (1/2:ℝ)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h₂
    have h₃ := ENNReal.Tendsto.mul_const h₂ (Or.inr hM₁)
    rw [zero_mul] at h₃
    have h₄ := (h₃.ennrpow_const (1/2:ℝ))
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h₄
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h₄ (Or.inr hK₁)
  have hδ : 0<ENNReal.ofReal (ε/2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  obtain ⟨r,hr,hrε⟩ := ((eventually_gt_atTop (0:ℝ)).and (hExp'.eventually_le_const hδ)).exists
  have ht : Tendsto ENNReal.ofReal (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : ContinuousAt ENNReal.ofReal (0:ℝ) := ENNReal.continuous_ofReal.continuousAt
    simpa only [ENNReal.ofReal_zero] using hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have ht₁ := ht.ennrpow_const (1/2:ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at ht₁
  have ht₂ : Tendsto (fun e : ℝ ↦ H₁*(ENNReal.ofReal e)^(1/2:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul ht₁ (Or.inr hH₁)
  have hpos : ∀ᶠ e in 𝓝[>] (0:ℝ),0<e := self_mem_nhdsWithin
  obtain ⟨e,he,heε⟩ := (hpos.and (ht₂.eventually_le_const hδ)).exists
  refine ⟨e,r,he,hr,(add_le_add hrε heε).trans_eq ?_⟩
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le,add_halves]

end NHBandPoisson
