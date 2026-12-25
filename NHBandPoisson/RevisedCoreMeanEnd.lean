module

public import NHBandPoisson.RevisedCoreMeanSplit
public import NHBandPoisson.RevisedCoreIntervalEstimate

/-! Exponential decay of the full mean of the interval evaluation
operator. The normalization in revisedCoreHS divides by √W. The result
also discharges the interval estimate in the earlier moment argument. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


theorem revisedCore_end_map_mean {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ d > 0, ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, W≤n → n≤W^2 → ∀ hn : 2 ≤ n,
      ∀ w ∈ bulk δ, ∀ k : Fin n, ∀ r : ℕ, 2 ≤ r → r ≤ k.val → k.val+r<n →
      ∀ j : Fin 2, (∫⁻ X, ENNReal.ofReal (revisedCoreHS W (revisedCoreEndMap hn k w j X))
        ∂openMatrixLaw W n) ≤ ENNReal.ofReal (C*Real.exp (-d*r/W)) := by
  obtain ⟨A,hA,b,hb,hsharp⟩ := revisedCore_mean_sharp_tail hδ hδ'
  obtain ⟨D,_,hcrude⟩ := revisedCore_mean_crude_tail hδ hδ'
  let d := min (1/128:ℝ) (b/48)
  have hd : 0<d := by unfold d; positivity
  refine ⟨d,hd,1+10*(4096*(A+1)),by positivity,?_⟩
  filter_upwards [hsharp,hcrude,eventually_ge_atTop 1,
    revisedCore_absorb_polynomial 19 D (by positivity : 0<b/40)]
    with W hs hc hw hD n hL hL' hn w hw' k r hr hk hk' j
  have hwp : 0 < (W:ℝ) := by positivity
  have hr' : (r:ℝ) ≤ (W:ℝ)^2 := by exact_mod_cast (show r ≤ W^2 by omega)
  refine revisedCore_mean_of_tail _ _
    ((measurable_matrixSquareMass.comp (measurable_revisedCoreEndMap W hn k w j)).sqrt.div_const _)
    (fun _ ↦ div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Real.exp_pos _) (by positivity) ?_
  intro t ht
  have ht' := (Real.exp_pos _).trans_le ht
  have h := revisedCore_combine_mean_tails hwp (Nat.cast_nonneg _) hr' hA hb hd
    (min_le_left _ _) (min_le_right _ _) rfl ht hD
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h)
  rw [ENNReal.ofReal_min]
  exact le_min (hs n hL hL' hn w hw' k r hr hk hk' j t ht') (hc n hL hL' hn w hw' k j t ht')

theorem revisedCore_end_decay : RevisedCoreEndDecay := by
  intro δ hδ hδ'
  obtain ⟨d,hd,C,hC,h⟩ := revisedCore_end_map_mean hδ hδ'
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  refine ⟨d/6,by positivity,C,hC.le,M,?_⟩
  intro W n r hw _ hL hL' hn hr w hz k hk hk' j
  refine ⟨measurable_revisedCoreEndMap W hn k w j, (hM W hw n hL hL' hn w hz k r hr hk hk' j).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC.le))⟩
  unfold revisedCoreTolerance
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le
    (le_add_of_nonneg_right (by positivity)) _)
  rw [← Real.exp_nat_mul]
  apply le_of_eq
  congr 1
  push_cast
  ring

theorem revisedCore_interval_estimate : RevisedCoreIntervalEstimate :=
  revisedCoreIntervalEstimate_of_endDecay revisedCore_end_decay


end NHBandPoisson

