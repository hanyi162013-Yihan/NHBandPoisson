module

public import NHBandPoisson.RevisedCoreShiftBoth
public import NHBandPoisson.RevisedCoreMeanSharp
public import NHBandPoisson.RevisedCoreOrdinaryMean

/-! Combination of the first and three-halves moments of the ordinary
column with the exceptional energy tail. Since the path length is at
most W², the polynomial price remains exponentially small on the scale
of the distance divided by W. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


theorem revisedCore_shift_rate {W l A b d K : ℝ} (hw : 0 < W) (hl : 0 ≤ l)
    (hl' : l ≤ W^2) (hA : 0 < A) (hd : 0 < d) (hd₀ : d ≤ 1/32)
    (hd₁ : d ≤ b/2) (hK : 0 < K) (hs : W^2 ≤ Real.exp (b/2*W)) :
    ENNReal.ofReal K * (ENNReal.ofReal K *
      (ENNReal.ofReal (A*Real.exp (-l/(32*W))) + ENNReal.ofReal (W^2) * ENNReal.ofReal (Real.exp (-b*W)))) ≤
      ENNReal.ofReal ((K * (K * (A+1))) * Real.exp (-(d/W)*l)) := by
  have h₀ : Real.exp (-l/(32*W)) ≤ Real.exp (-(d/W)*l) := by
    rw [Real.exp_le_exp,show -l/(32*W) = -((1/32)/W)*l by ring]
    exact mul_le_mul_of_nonneg_right (neg_le_neg
      (div_le_div_of_nonneg_right hd₀ hw.le)) hl
  have h₁ : W^2 * Real.exp (-b*W) ≤ Real.exp (-(d/W)*l) := by
    refine (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    have hh := (mul_le_mul_of_nonneg_left hl' hd.le).trans
      (mul_le_mul_of_nonneg_right hd₁ (sq_nonneg W))
    field_simp
    nlinarith
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ W^2),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hK.le,← ENNReal.ofReal_mul hK.le]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc K (K * _),mul_assoc K (A+1),add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h₀ hA.le) h₁) hK.le) hK.le

theorem revisedCore_completion_mean {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∃ d > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, W ≤ n → n ≤ W^2 →
      ∀ w ∈ bulk δ, ∀ i : Site W n, revisedCoreEnd i.1 → ∀ k : Fin n, ∀ l : ℕ,
      (∀ a ∈ revisedCoreBlocks k, l ≤ openBlockDistance i.1 a) →
      (∫⁻ X, ENNReal.ofReal (revisedCoreWindowQuot i k (revisedCoreCompletion w X)) ∂openMatrixLaw W n) ≤
        ENNReal.ofReal (C * Real.exp (-(d/W)*(l:ℝ))) := by
  obtain ⟨A,hA,h⟩ := revisedCore_ordinary_mean_all hδ hδ'
  obtain ⟨c,⟨hc,hc'⟩,b,hb,hB⟩ := direction_open_max_exponential hδ hδ'.le
  obtain ⟨N,hN,hp⟩ := revisedCore_choose_price
  let K := revisedCoreTransferCost N c
  have hK : 0 < K := revisedCoreTransferCost_pos hN hc hc'
  let d := min (1/32 : ℝ) (b/2)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨K*(K*(A+1)),by positivity,d,hd,?_⟩
  filter_upwards [h,hB,revisedCore_absorb_polynomial 2 1 (by positivity : 0<b/2),
    eventually_ge_atTop 4] with W hW he hsize hw n hL hL' w hz i hi k l hl
  have hn : 2 ≤ n := by omega
  have hwp : 0 < (W:ℝ) := by positivity
  rw [one_mul] at hsize
  have hlen : (n:ℝ) ≤ Real.exp (b*W) := by
    refine (le_trans (by exact_mod_cast hL') hsize).trans ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hwp.le)
  have hu (a : Fin n) :
      openMatrixLaw W n {X | 1-c < directionEnergy w (revisedCoreOpenWindow i a w X)} ≤
        ENNReal.ofReal (Real.exp (-b*W)) :=
    by
      refine le_trans (measure_mono ?_) (he n hL hlen w hz i)
      exact fun _ h ↦ ⟨a,h⟩
  have hl' : (l:ℝ) ≤ (W:ℝ)^2 := by
    have h₁ := hl k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩)
    unfold openBlockDistance at h₁
    exact_mod_cast (show l ≤ W^2 by omega)
  refine (revisedCore_shift_both hw hn (le_trans hz (sub_le_self _ hδ.le)) hN hp hc hc'
    i hi k _ hu).trans ?_
  refine le_trans ?_ (revisedCore_shift_rate hwp (Nat.cast_nonneg _) hl' hA hd
    (min_le_left _ _) (min_le_right _ _) hK hsize)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (hW n hn hL' w hz i k l hl) le_rfl) zero_le) zero_le

end NHBandPoisson

