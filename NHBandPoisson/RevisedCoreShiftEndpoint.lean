module

public import NHBandPoisson.RevisedCoreShiftRate
public import NHBandPoisson.RevisedCoreEndpoint

/-! Equation (6.8) for the inverse of the hybrid matrix with unshifted
Gaussian ends and ordinary shifted interior rows. The integrable column
norm before normalization has the expected factor √W. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


theorem revisedCore_endpoint_column : RevisedCoreEndpointColumn := by
  intro δ hδ hδ'
  obtain ⟨C,hC,d,hd,h⟩ := revisedCore_completion_mean hδ hδ'
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  refine ⟨3 * Real.sqrt 3 * C,by positivity,d,hd,M,?_⟩
  intro W n hw hW hn hn' w hz i hi k l hl
  refine (revisedCore_source_integral hW w i k).trans ?_
  refine (mul_le_mul_of_nonneg_left (hM W hw n hn hn' w hz i hi k l hl) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact congrArg ENNReal.ofReal (by ring)

theorem revisedCore_equation_6_8 {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∃ d > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, W ≤ n → n ≤ W^2 →
      ∀ w ∈ bulk δ, ∀ i : Site W n, revisedCoreEnd i.1 → ∀ k : Fin n, ∀ l : ℕ,
      (∀ a ∈ revisedCoreBlocks k, l ≤ openBlockDistance i.1 a) →
      Integrable (fun X ↦ ‖revisedCoreInverseWindow i k (revisedCoreCompletion w X)‖)
        (openMatrixLaw W n) ∧
      (∫ X, ‖revisedCoreInverseWindow i k (revisedCoreCompletion w X)‖ ∂openMatrixLaw W n) ≤
        C*Real.sqrt W * Real.exp (-(d/W)*(l:ℝ)) := by
  obtain ⟨C,hC,d,hd,M,hM⟩ := revisedCore_endpoint_column δ hδ hδ'
  refine ⟨C,hC,d,hd,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 1] with W hw hW n hn hn' w hz i hi k l hl
  let F (X : BandMatrix W n) := ‖revisedCoreInverseWindow i k (revisedCoreCompletion w X)‖
  let G (X : BandMatrix W n) := revisedCoreNorm (Function.Embedding.refl _) i k 0
    (revisedCoreCompletion w X)
  have he (X) : F X = Real.sqrt W * G X := by
    unfold G
    rw [revisedCoreNorm_open_eq,mul_div_cancel₀ _ (by positivity : Real.sqrt (W:ℝ) ≠ 0)]
    simp [F,revisedCoreInverseWindow,revisedCoreOpenWindow,revisedCoreColumn,shiftedBandMatrix]
  let μ := openMatrixLaw W n
  have hF : Measurable F :=
    ((measurable_revisedCoreInverseWindow i k).comp (measurable_revisedCoreCompletion W n w)).norm
  have h₀ : 0 ≤ᵐ[μ] F := .of_forall fun _ ↦ norm_nonneg _
  have hI : (∫⁻ X, ENNReal.ofReal (F X) ∂μ) ≤
      ENNReal.ofReal (C*Real.sqrt W * Real.exp (-(d/W)*(l:ℝ))) := by
    simp_rw [he,ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_of_nonneg_left (hM W n hw hW hn hn' w hz i hi k l hl) zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact congrArg ENNReal.ofReal (by ring)
  have hi' : Integrable F μ := ⟨hF.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal h₀).mpr (hI.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hi',(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((ofReal_integral_eq_lintegral_ofReal hi' h₀).trans_le hI)⟩

end NHBandPoisson

