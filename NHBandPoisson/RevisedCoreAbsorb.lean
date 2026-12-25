module

public import NHBandPoisson.RevisedCoreEndProbability

/-! Absorption of the two comparison errors. Both are charged on the
same interior event. The projective cutoff can therefore be chosen
once for all bandwidths. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W n N : ℕ} {w : ℂ} {s c : ℝ}
local notation "R" => Site W 2
local notation "μ" => (openMatrixLaw W n)

theorem revisedCore_choose_price :
    ∃ N : ℕ, 0 < N ∧ revisedCorePrice N ≤ ENNReal.ofReal (1/16384) := by
  have hp := revisedCoreMoveCost_pos
  obtain ⟨N,hN⟩ := exists_nat_gt ((16*revisedCoreMoveCost+1)*16384)
  have hn : 0 < (N:ℝ) := lt_trans (by positivity) hN
  refine ⟨N,by exact_mod_cast hn,ENNReal.ofReal_le_ofReal ?_⟩
  rw [div_le_div_iff₀ hn (by norm_num)]
  linarith

theorem revisedCore_absorb_probability (hW : 0 < W) {p : ℝ≥0∞} (hp : p ≠ ∞) {U : ℝ} (hu : 0 ≤ U)
    (h : ENNReal.ofReal ((W:ℝ)/1024)*p ≤
      (Fintype.card (Site W 2):ℝ≥0∞) * (ENNReal.ofReal U +
        4 * ENNReal.ofReal (1/16384) * p)) : p ≤ ENNReal.ofReal (4096*U) := by
  have h' := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_add
    ENNReal.ofReal_ne_top (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal hu,
    ENNReal.toReal_ofReal (by norm_num),ENNReal.toReal_natCast,
    show (Fintype.card (Site W 2):ℝ) = 2*W by simp [Site]] at h'
  norm_num at h'
  rw [← ENNReal.ofReal_toReal hp]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < W)
  linarith

theorem revisedCore_large_end_bound (hW : 4 ≤ W) (hn : 2 ≤ n) (hw : ‖w‖^2 ≤ 1)
    (hN : 0 < N) (hp : revisedCorePrice N ≤ ENNReal.ofReal (1/16384))
    (hc : 0 < c) (hc' : c ≤ 1) (hs : 0 < s) (k : Fin n) (b : Fin 2)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hdir : ∀ i : Site W n, ∀ a : Fin n, μ {X | 1-c <
      directionEnergy w (revisedCoreOpenWindow i a w X)} ≤ ENNReal.ofReal B)
    (hord : ∀ i : Site W n, revisedCoreEnd i.1 →
      μ {X | shiftedBandMatrix X w ∈ revisedCoreEndEvent i k
        (revisedCoreLoss N c*(revisedCoreLoss N c*revisedCoreRatioLevel s))} ≤ ENNReal.ofReal A) :
    μ (revisedCoreLargeEnd W hn k w b s) ≤ ENNReal.ofReal (4096*(A+B)) := by
  let S := revisedCoreLargeEnd W hn k w b s
  have hS := measurable_revisedCoreLargeEnd W hn k w b s
  have huse := revisedCoreLargeEnd_uses W hn k w b s
  have hW' : 0 < W := by omega
  refine revisedCore_absorb_probability hW' (measure_ne_top _ _) (add_nonneg hA hB)
    ((revisedCore_end_probability hW' hn k w b hs).trans ?_)
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j _
  let i := revisedCoreEnds W hn j
  have hi : revisedCoreEnd i.1 := revisedCoreEndBlock_end hn j.1
  have ht : 0 ≤ revisedCoreRatioLevel s := sq_nonneg _
  refine (revisedCore_two_ends hW hn hw hN hc hc' ht i hi k S hS huse _ (hdir i)).trans ?_
  rw [ENNReal.ofReal_add hA hB]
  exact add_le_add (add_le_add (hord i hi) le_rfl)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp zero_le) zero_le)

end NHBandPoisson
