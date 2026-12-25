module

public import NHBandPoisson.RevisedCoreOrdinaryMeanPower

/-! The ordinary path contribution to the comparison of the two shifts.
The two powers of the norm quotient come from p=1/2 and p=3/4 in (4.4). -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

theorem revisedCore_ordinary_mean_all {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
      ∀ w ∈ bulk δ, ∀ i : Site W n, ∀ k : Fin n, ∀ l : ℕ,
      (∀ a ∈ revisedCoreBlocks k, l ≤ openBlockDistance i.1 a) →
      (∫⁻ X, ENNReal.ofReal (revisedCoreWindowQuot i k (shiftedBandMatrix X w) +
        (revisedCoreWindowQuot i k (shiftedBandMatrix X w))^(3/2:ℝ)) ∂openMatrixLaw W n) ≤
        ENNReal.ofReal (C * Real.exp (-(l:ℝ)/(32*W))) := by
  obtain ⟨C,hC,h⟩ := revisedCore_ordinary_moment hδ hδ'
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h] with W hW n hn hn' w hz i k l hl
  have h₁ := hW n hn hn' w hz i k l hl (1/2) (by constructor <;> norm_num)
  have h₂ := hW n hn hn' w hz i k l hl (3/4) (by constructor <;> norm_num)
  rw [show (2:ℝ)*(1/2) = 1 by norm_num] at h₁
  simp only [Real.rpow_one] at h₁
  rw [show (2:ℝ)*(3/4) = 3/2 by norm_num] at h₂
  have hm : Measurable (fun X ↦ ENNReal.ofReal (revisedCoreWindowQuot i k (shiftedBandMatrix X w))) :=
    ((measurable_revisedCoreWindowQuot i k).comp (continuous_shiftedBandMatrix w).measurable).ennreal_ofReal
  simp_rw [ENNReal.ofReal_add (revisedCoreWindowQuot_nonneg _ _ _)
    (Real.rpow_nonneg (revisedCoreWindowQuot_nonneg _ _ _) _)]
  rw [lintegral_add_left hm]
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← two_mul,mul_assoc]

theorem revisedCore_ordinary_mean {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, W ≤ n → n ≤ W^2 →
      ∀ w ∈ bulk δ, ∀ i : Site W n, ∀ k : Fin n, ∀ l : ℕ,
      (∀ a ∈ revisedCoreBlocks k, l ≤ openBlockDistance i.1 a) →
      (∫⁻ X, ENNReal.ofReal (revisedCoreWindowQuot i k (shiftedBandMatrix X w) +
        (revisedCoreWindowQuot i k (shiftedBandMatrix X w))^(3/2:ℝ)) ∂openMatrixLaw W n) ≤
        ENNReal.ofReal (C * Real.exp (-(l:ℝ)/(64*W))) := by
  obtain ⟨C,hC,h⟩ := revisedCore_ordinary_mean_all hδ hδ'
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with W hW hw n hn hn' w hz i k l hl
  refine (hW n (hw.trans hn) hn' w hz i k l hl).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le))
  have hw' : 0 < W := by omega
  field_simp
  linarith

end NHBandPoisson
