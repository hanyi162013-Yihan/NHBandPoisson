module

public import NHBandPoisson.PoissonColumnTransferCost
public import NHBandPoisson.PoissonDirectionFixed

/-! A common shift comparison for all ordinary paths above a fixed
minimum length. The length threshold depends only on the bulk disk. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


def poissonTransferMoment (W n : ℕ) (w : ℂ)
    (f : BandMatrix W n → ℝ) : ℝ≥0∞ :=
  ∫⁻ X, ENNReal.ofReal (f (shiftedBandMatrix X w) +
    f (shiftedBandMatrix X w) ^ (3/2:ℝ)) ∂openMatrixLaw W n

/-- Removing both end shifts costs a fixed factor plus an exponentially
small error, uniform for both kinds of column-norm ratios. -/
theorem poisson_column_fixed_transfer {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ K > 0, ∃ b > 0, ∀ᶠ W : ℕ in atTop,
    ∀ n : ℕ, m ≤ n → n ≤ W^2 → ∀ w ∈ bulk δ, ∀ i : Site W n,
    revisedCoreEnd i.1 → ∀ k : Fin n, ∀ A > 0, ∀ x : ℝ,
    ∀ f ∈ ({revisedCoreWindowQuot i k, revisedCoreBlockQuot i k} : Set (BandMatrix W n → ℝ)),
    poissonTransferMoment W n w f ≤ ENNReal.ofReal (A * Real.exp x) →
    (∫⁻ X, ENNReal.ofReal (f (revisedCoreCompletion w X)) ∂openMatrixLaw W n) ≤
      ENNReal.ofReal (K*(K*(A+1)) * (Real.exp x + Real.exp (-b*W))) := by
  obtain ⟨m,hm,c₀,⟨hc₀,_⟩,b,hb,hB⟩ := direction_open_fixed_exponential hδ hδ'.le
  let c := min c₀ (1/4)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1/4 := min_le_right _ _
  have hc₁ : c ≤ 1 := by linarith
  obtain ⟨N,hN,hp⟩ := revisedCore_choose_price
  let K := revisedCoreTransferCost N c
  have hK : 0 < K := revisedCoreTransferCost_pos hN hc hc₁
  refine ⟨m,hm,K,hK,b/2,half_pos hb,?_⟩
  filter_upwards [hB,revisedCore_absorb_polynomial 2 1 (half_pos hb),
    eventually_ge_atTop 4] with W he hs hw n hL hL' w hz i hi k A hA x f hf h
  rw [one_mul] at hs
  have hlen : (n:ℝ) ≤ Real.exp (b*W) := by
    refine (le_trans (by exact_mod_cast hL') hs).trans ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (half_le_self hb.le) (by positivity))
  have hu (a : Fin n) :
      openMatrixLaw W n {X | 1-c < directionEnergy w (revisedCoreOpenWindow i a w X)} ≤
        ENNReal.ofReal (Real.exp (-b*W)) := by
    refine le_trans (measure_mono ?_) (he n hL hlen w hz i)
    exact fun _ hx ↦ ⟨a,lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) _) hx⟩
  have hw' : ‖w‖^2 ≤ 1 := le_trans hz (sub_le_self _ hδ.le)
  rcases hf with rfl | hf
  · exact poisson_column_transfer_cost hK hA hs
      (revisedCore_shift_both hw (hm.trans hL) hw' hN hp hc hc₁ i hi k _ hu) h
  · rw [mem_singleton_iff] at hf
    subst f
    exact poisson_column_transfer_cost hK hA hs
      (revisedCore_block_shift_both hw (hm.trans hL) hw' hN hp hc hc' i hi k _ hu) h

end NHBandPoisson

