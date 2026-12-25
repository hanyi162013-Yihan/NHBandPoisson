module

public import NHBandPoisson.RevisedCoreMeanTest
public import NHBandPoisson.PoissonDirectionRate

/-! The sharp endpoint tail, up to an exponentially small probability.
Unlike a moment estimate of order one, the 3/2 power is integrable
at infinity. A separate crude bound will handle the exceptional set. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


theorem revisedCore_absorb_polynomial (d : ℕ) (C : ℝ) {b : ℝ} (hb : 0<b) :
    ∀ᶠ W : ℕ in atTop, C*(W:ℝ)^d ≤ Real.exp (b*W) := by
  have ht := (direction_exp_rate d hb C).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_le_const zero_lt_one] with W hw
  simp only [Function.comp_apply,neg_mul,Real.exp_neg] at hw
  rw [← mul_assoc,mul_comm _ C,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul] at hw
  exact hw

theorem revisedCore_mean_sharp_tail {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ A > 0, ∃ b > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, W≤n → n≤W^2 → ∀ hn : 2 ≤ n,
      ∀ w ∈ bulk δ, ∀ k : Fin n, ∀ r : ℕ, 2 ≤ r → r ≤ k.val → k.val+r<n →
      ∀ j : Fin 2, ∀ s : ℝ, 0<s →
      openMatrixLaw W n {X | s < revisedCoreHS W (revisedCoreEndMap hn k w j X)} ≤
        ENNReal.ofReal (4096*(A*Real.exp (-(r:ℝ)/(64*W)) / s^(3/2:ℝ) + Real.exp (-b*W))) := by
  obtain ⟨C,hC,hM⟩ := revisedCore_ratio_moment hδ hδ'
  obtain ⟨c,⟨hc,hc'⟩,b,hb,hB⟩ := direction_open_max_exponential hδ hδ'.le
  obtain ⟨N,hN,hp⟩ := revisedCore_choose_price
  let D := revisedCoreLoss N c
  have hD : 0 < D := revisedCoreLoss_pos hN hc
  refine ⟨3*C/(D/3145728)^(3/2:ℝ),by positivity,b,hb,?_⟩
  filter_upwards [hM,hB,revisedCore_absorb_polynomial 2 1 hb,eventually_ge_atTop 4]
    with W hW he hsize hw n hL hL' hn w hz k r hr hk hk' j s hs
  have hwp : 0<W := by omega
  have hl : (n:ℝ) ≤ Real.exp (b*W) := by
    rw [one_mul] at hsize
    exact le_trans (by exact_mod_cast hL') hsize
  refine (measure_mono (show _ ⊆ revisedCoreLargeEnd W hn k w j s from fun X h ↦
    (show s < revisedCoreHS W (revisedCoreEndMap hn k w j X) from h).le)).trans ?_
  apply revisedCore_large_end_bound hw hn (le_trans hz (sub_le_self _ hδ.le)) hN hp hc hc' hs k j
    (by positivity) (by positivity)
  · intro i a
    refine le_trans (measure_mono ?_) (he n hL hl w hz i)
    exact fun _ h ↦ ⟨a,h⟩
  · intro i hi
    have h (a : Fin n) (ha : a ∈ revisedCoreBlocks k) :
        (∫⁻ X, ENNReal.ofReal ((probeMassRatio i a (pinnedRowCandidate X w i))^(3/2:ℝ))
          ∂openMatrixLaw W n) ≤ ENNReal.ofReal (C*Real.exp (-(r:ℝ)/(64*W))) := by
      have hdist : r ≤ 2*openBlockDistance i.1 a := by
        have ha' := (Finset.mem_filter.mp ha).2
        unfold OpenAdjacent at ha'
        unfold openBlockDistance
        unfold revisedCoreEnd at hi
        omega
      have hd : (r:ℝ) ≤ 2*(openBlockDistance i.1 a:ℝ) := by exact_mod_cast hdist
      refine (hW n hL hL' w hz i a).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le))
      field_simp
      linarith
    refine (revisedCore_endpoint_test_moment hwp w i k hs hD (by positivity) h).trans_eq ?_
    congr 1
    ring


end NHBandPoisson

