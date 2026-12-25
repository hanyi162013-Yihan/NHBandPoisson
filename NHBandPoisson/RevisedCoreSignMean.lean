module

public import NHBandPoisson.RevisedCoreSigns

/-! First moments of sign-invariant sums. All estimates use nonnegative
integrals, so inverse moments need not be known finite in advance. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {J E Ω : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem revisedCore_sign_expectation (μ : Measure Ω) (X : J → Ω → E)
    (hm : ∀ j, Measurable (X j)) {A : ℝ≥0∞}
    (hσ : ∀ σ : J → Bool, (∫⁻ t,
      ENNReal.ofReal ‖∑ j, revisedCoreSign σ j • X j t‖ ∂μ) ≤ A) :
    (∫⁻ t, ENNReal.ofReal (Real.sqrt (∑ j, ‖X j t‖^2)) ∂μ) ≤ ENNReal.ofReal 8 * A := by
  let F (σ : J → Bool) (t : Ω) := ENNReal.ofReal ‖∑ j, revisedCoreSign σ j • X j t‖
  have mF (σ : J → Bool) : Measurable (F σ) :=
    (Finset.measurable_fun_sum _ (fun j _ ↦ (hm j).const_smul (revisedCoreSign σ j))).norm.ennreal_ofReal
  let N := (Fintype.card (J → Bool):ℝ)
  have hn : 0 < N := by unfold N; positivity
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hn).ne' ENNReal.ofReal_ne_top).mp
  have hp (t : Ω) : ENNReal.ofReal N * ENNReal.ofReal (Real.sqrt (∑ j, ‖X j t‖^2)) ≤
      ENNReal.ofReal 8 * ∑ σ, F σ t := by
    unfold F
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _),
      ← ENNReal.ofReal_mul hn.le,← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (revisedCore_sign_lower (fun j ↦ X j t))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono hp).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum _ (fun σ _ ↦ mF σ),
    mul_left_comm (ENNReal.ofReal N)]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (fun σ _ ↦ hσ σ)).trans_eq ?_) zero_le
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,show N = _ from rfl,ENNReal.ofReal_natCast]

theorem revisedCore_weighted_sign_expectation (μ : Measure Ω) (X : J → Ω → E)
    (hm : ∀ j, Measurable (X j)) (c : J → ℝ) (hc : ∀ j, 0 ≤ c j) {A : ℝ≥0∞}
    (hσ : ∀ σ : J → Bool, (∫⁻ t,
      ENNReal.ofReal ‖∑ j, revisedCoreSign σ j • X j t‖ ∂μ) ≤ A) :
    (∑ j, ENNReal.ofReal (c j) * ∫⁻ t, ENNReal.ofReal ‖X j t‖ ∂μ) ≤
      ENNReal.ofReal (Real.sqrt (∑ j, (c j)^2)) * (ENNReal.ofReal 8 * A) := by
  let F (j : J) (t : Ω) := ENNReal.ofReal (c j) * ENNReal.ofReal ‖X j t‖
  have mF (j : J) : Measurable (F j) := measurable_const.mul (hm j).norm.ennreal_ofReal
  have hp (t : Ω) : (∑ j, F j t) ≤
      ENNReal.ofReal (Real.sqrt (∑ j, (c j)^2)) *
      ENNReal.ofReal (Real.sqrt (∑ j, ‖X j t‖^2)) := by
    unfold F
    simp_rw [← ENNReal.ofReal_mul (hc _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (hc j) (norm_nonneg _)),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ c (fun j ↦ ‖X j t‖))
  have he := lintegral_mono (μ := μ) hp
  rw [lintegral_finsetSum _ (fun j _ ↦ mF j),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at he
  unfold F at he
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at he
  exact he.trans (mul_le_mul_of_nonneg_left (revisedCore_sign_expectation μ X hm hσ) zero_le)

end NHBandPoisson
