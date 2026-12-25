module

public import NHBandPoisson.PoissonRatioAll

/-! Section 6.2. The three-halves moment of the deleted-row norm ratio
is exactly the three-quarter power of the block-mass ratio. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem revisedCore_ratio_pow (i : Site W n) (j : Fin n) (v : BandVector W n) :
    probeMassRatio i j v ^ (3/2:ℝ) = (blockMass v j / blockMass v i.1) ^ (3/4:ℝ) := by
  have hm (k : Fin n) : 0 ≤ blockMass v k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [probeMassRatio,Real.sqrt_eq_rpow,← Real.rpow_mul (div_nonneg (hm _) (hm _))]
  norm_num

theorem revisedCore_ratio_pow_le (i : Site W n) (j : Fin n) (w : ℂ) (X : BandMatrix W n) :
    probeMassRatio i j (pinnedRowCandidate X w i) ^ (3/2:ℝ) ≤
      Real.exp (-(3/4:ℝ) * openColumnLogRatio i j w X) := by
  let v := pinnedRowCandidate X w i
  have hm (k : Fin n) : 0 ≤ blockMass v k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [revisedCore_ratio_pow]
  change (blockMass v j / blockMass v i.1) ^ (3/4:ℝ) ≤
    Real.exp (-(3/4:ℝ) * Real.log (blockMass v i.1 / blockMass v j))
  rcases (div_nonneg (hm j) (hm i.1)).eq_or_lt with h|h
  · rw [← h,Real.zero_rpow (by norm_num : (3/4:ℝ) ≠ 0)]
    exact Real.exp_nonneg _
  rw [Real.rpow_def_of_pos h,← inv_div,Real.log_inv]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem revisedCore_ratio_moment {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ C>0, ∀ᶠ W:ℕ in atTop, ∀ n:ℕ, W≤n → n≤W^2 → ∀ w∈bulk δ,
    ∀ i : Site W n, ∀ j : Fin n,
      (∫⁻ X, ENNReal.ofReal ((probeMassRatio i j (pinnedRowCandidate X w i))^(3/2:ℝ))
        ∂openMatrixLaw W n) ≤
      ENNReal.ofReal (C * Real.exp (-(openBlockDistance i.1 j:ℝ)/(32*W))) := by
  obtain ⟨C,hC,h⟩ := poisson_equation_4_4 hδ hδ'
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℕ)] with W hW hw n hn hn' w hw' i j
  obtain ⟨hI,hB⟩ := (hW n (hw.trans hn) hn' w hw' i j).1 (3/4) (by constructor <;> norm_num)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hB)
  rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  exact lintegral_mono fun X ↦ ENNReal.ofReal_le_ofReal (revisedCore_ratio_pow_le i j w X)

end NHBandPoisson
