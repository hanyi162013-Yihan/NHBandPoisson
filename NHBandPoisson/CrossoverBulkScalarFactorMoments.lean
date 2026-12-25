module

public import NHBandPoisson.CrossoverBulkNormalizedScalarFactor
public import NHBandPoisson.CrossoverCompactClippedLikelihoodMoment

/-! An exponential chart-energy envelope supplies the fourth moments
required for replacing a normalized scalar factor under likelihoods. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem integrable_and_integral_norm_fourth_sub_le_of_chart_envelope
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω→ℂ) (hf : Measurable f) (A : Set Ω) (hA : MeasurableSet A)
    (E : Ω→ℝ) (c : ℂ) {H C : ℝ} (hC : 0≤C)
    (hNorm : ∀ x∈A,‖f x‖≤Real.exp (H*E x))
    (hMom : (∫⁻ x in A,ENNReal.ofReal (Real.exp (4*H*E x)) ∂μ)≤ENNReal.ofReal C) :
    let g x := A.indicator f x
    Integrable (fun x ↦ ‖g x-c‖^4) μ ∧
      (∫ x,‖g x-c‖^4 ∂μ)≤16*(C+‖c‖^4) := by
  intro g
  have hg : Measurable g := hf.indicator hA
  have hPt (x : Ω) : ENNReal.ofReal (‖g x‖^4)≤
      A.indicator (fun z ↦ ENNReal.ofReal (Real.exp (4*H*E z))) x := by
    by_cases hx : x∈A
    · rw [Set.indicator_of_mem hx]
      apply ENNReal.ofReal_le_ofReal
      have h := pow_le_pow_left₀ (norm_nonneg _) (hNorm x hx) 4
      rw [← Real.exp_nat_mul] at h
      simpa only [g,Set.indicator_of_mem hx,Nat.cast_ofNat,mul_assoc] using h
    · rw [Set.indicator_of_notMem hx]
      simp only [g,Set.indicator_of_notMem hx,norm_zero,zero_pow (by decide : (4:ℕ) ≠ 0),ENNReal.ofReal_zero,le_rfl]
  have hBound : (∫⁻ x,ENNReal.ofReal (‖g x‖^4) ∂μ)≤ENNReal.ofReal C := by
    refine (lintegral_mono hPt).trans ?_
    rwa [lintegral_indicator hA]
  have hI : Integrable (fun x ↦ ‖g x‖^4) μ := ⟨(hg.norm.pow_const 4).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ pow_nonneg (norm_nonneg _) _)).mpr
      (hBound.trans_lt ENNReal.ofReal_lt_top)⟩
  have hI₄ : (∫ x,‖g x‖^4 ∂μ)≤C := by
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) _)]
    exact hBound
  have hSub (x : Ω) : ‖g x-c‖^4≤16*(‖g x‖^4+‖c‖^4) := by
    have h₁ := (norm_sub_le (g x) c).trans (add_le_add (le_max_left ‖g x‖ ‖c‖) (le_max_right ‖g x‖ ‖c‖))
    refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 4).trans ?_
    rw [← two_mul,mul_pow,show (2:ℝ)^4=16 by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rcases le_total ‖g x‖ ‖c‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)
  have hI' : Integrable (fun x ↦ 16*(‖g x‖^4+‖c‖^4)) μ :=
    (hI.add (integrable_const (‖c‖^4))).const_mul _
  have hSubI : Integrable (fun x ↦ ‖g x-c‖^4) μ :=
    hI'.mono' ((hg.sub_const c).norm.pow_const 4).aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hSub x)
  refine ⟨hSubI,(integral_mono hSubI hI' hSub).trans ?_⟩
  rw [integral_const_mul,integral_add hI (integrable_const (‖c‖^4)),integral_const,probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add hI₄ le_rfl) (by norm_num)

end NHBandPoisson
