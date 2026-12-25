module

public import NHBandPoisson.RevisedCoreMeanEnd
public import NHBandPoisson.RevisedCoreTailActions

/-! For an exponentially small threshold ε the first moment is bounded by
C ε⁶. Markov's inequality at ε³ gives the same order ε³ for the tail,
uniformly in the choice of the end. -/

@[expose] public noncomputable section

open Filter

namespace NHBandPoisson

theorem revisedCore_exponential_end {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ d > 0, ∃ B ≥ 0, ∀ᶠ W : ℕ in atTop, ∀ n r : ℕ, W ≤ n → n ≤ W^2 →
      ∀ hn : 2 ≤ n, 2 ≤ r → ∀ w ∈ bulk δ, ∀ k : Fin n, r ≤ k.val → k.val+r < n →
      ∀ b : Fin 2, ∀ ε : ℝ, Real.exp (-d*r/W) ≤ ε →
      RevisedCoreTail (openMatrixLaw W n) W (revisedCoreEndMap hn k w b) ε B := by
  obtain ⟨d,hd,C,hC,h⟩ := revisedCore_end_map_mean hδ hδ'
  refine ⟨d/6,by positivity,C,hC.le,?_⟩
  filter_upwards [h] with W hW n r hL hL' hn hr w hz k hk hk' b ε hε
  apply RevisedCoreEvaluation.tail _ ((Real.exp_pos _).trans_le hε)
  refine ⟨measurable_revisedCoreEndMap W hn k w b,
    (hW n hL hL' hn w hz k r hr hk hk' b).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left ?_ hC.le))⟩
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hε _)
  rw [← Real.exp_nat_mul]
  apply le_of_eq
  congr 1
  push_cast
  ring

end NHBandPoisson
