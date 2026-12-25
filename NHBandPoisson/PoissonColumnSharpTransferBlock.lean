module

public import NHBandPoisson.PoissonColumnSharp
public import NHBandPoisson.RevisedCoreBlockMean

/-! Section 6.2. On the single block, both powers of the ratio can be
read from the pinned line. The common exponent is obtained at p = 3/4. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

/-- The power 2p of the actual inverse block quotient, with its
individual quadratic rate. -/
theorem poisson_sharp_transfer_block_power {δ ε : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) (hε : 0 < ε) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
      ∀ w ∈ bulk δ, ∀ i : Site W n, ∀ k : Fin n, ∀ p ∈ Ioc (0:ℝ) 1,
      (∫⁻ X, ENNReal.ofReal (revisedCoreBlockQuot i k (shiftedBandMatrix X w) ^ (2*p))
        ∂openMatrixLaw W n) ≤
        ENNReal.ofReal (C * Real.exp (((p^2-p)/2 + ε) * poissonColumnTime i k w)) := by
  obtain ⟨C,hC,h⟩ := poisson_column_pinned_power_of_sharp_mgf
    (poisson_ratio_sharp_mgf hδ hδ') hε
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with W hW hw n hn hn' w hz i k p hp
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hW n hn hn' w hz i k p hp)
  filter_upwards [ae_revisedCoreBlockQuot_ordinary hw w i k] with X he
  exact congrArg (fun t : ℝ ↦ ENNReal.ofReal (t ^ (2*p))) he

/-- The combined first and three-halves moment used in (6.8), with
an exact distance measured in units of W α. -/
theorem poisson_sharp_transfer_block {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (hε : 0 < ε) (_hε' : ε < 3/32) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
      ∀ w ∈ bulk δ, ∀ i : Site W n, ∀ k : Fin n,
      (∫⁻ X, ENNReal.ofReal (revisedCoreBlockQuot i k (shiftedBandMatrix X w) +
        (revisedCoreBlockQuot i k (shiftedBandMatrix X w))^(3/2:ℝ)) ∂openMatrixLaw W n) ≤
        ENNReal.ofReal (C * Real.exp (-(3/32-ε)*
          ((openBlockDistance i.1 k:ℝ)/probeRatioScale W (‖w‖^2)))) := by
  obtain ⟨C,hC,h⟩ := poisson_sharp_transfer_block_power hδ hδ' hε
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with W hW hw n hn hn' w hz i k
  have hs := (probeRatioScale_bounds (by positivity : (0:ℝ)<W) hδ
    (show ‖w‖^2 ∈ Icc (0:ℝ) (1-δ) from ⟨sq_nonneg _,hz⟩)).1
  have hτ : 0 ≤ poissonColumnTime i k w := div_nonneg (Nat.cast_nonneg _) hs.le
  have h₁ := hW n hn hn' w hz i k (1/2) (by constructor <;> norm_num)
  have h₂ := hW n hn hn' w hz i k (3/4) (by constructor <;> norm_num)
  rw [show (2:ℝ)*(1/2) = 1 by norm_num] at h₁
  simp only [Real.rpow_one] at h₁
  rw [show (2:ℝ)*(3/4) = 3/2 by norm_num,
    show ((3/4:ℝ)^2-3/4)/2 + ε = -(3/32-ε) by ring] at h₂
  have h₁' := h₁.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (show ((1/2:ℝ)^2-1/2)/2 + ε ≤ -(3/32-ε) by linarith) hτ)) hC.le))
  have hm : Measurable (fun X ↦ ENNReal.ofReal (revisedCoreBlockQuot i k (shiftedBandMatrix X w))) :=
    ((measurable_revisedCoreBlockQuot i k).comp (continuous_shiftedBandMatrix w).measurable).ennreal_ofReal
  simp_rw [ENNReal.ofReal_add (revisedCoreBlockQuot_nonneg _ _ _)
    (Real.rpow_nonneg (revisedCoreBlockQuot_nonneg _ _ _) _)]
  rw [lintegral_add_left hm]
  refine (add_le_add h₁' h₂).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← two_mul,mul_assoc]
  rfl

end NHBandPoisson
