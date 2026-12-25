module

public import NHBandPoisson.AlignedMinorChoices

/-! Width controls the total degree contributed by amplitude rows of each block. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

/-- The empirical sample size for an amplitude row. -/
noncomputable def amplitudeDrawSize (s : Finset (Site W (n + 1))) (k : Fin (n + 1)) : ℕ :=
  ⌈alignedAmplitudeMultiplier s k⌉₊

theorem alignedAmplitudeMultiplier_le_drawSize (s : Finset (Site W (n + 1))) (k : Fin (n + 1)) :
    alignedAmplitudeMultiplier s k ≤ (amplitudeDrawSize s k : ℝ) := Nat.le_ceil _

theorem three_le_amplitudeDrawSize (a : Fin W) {s : Finset (Site W (n + 1))}
    (hs : s ∈ transverseDiagonalSubsets a) (k : Fin (n + 1)) :
    3 ≤ amplitudeDrawSize s k := by
  exact_mod_cast (three_le_alignedAmplitudeMultiplier a hs k).trans (alignedAmplitudeMultiplier_le_drawSize s k)

theorem amplitudeDrawSize_mul_survivingBlockRows_le (a : Fin W) {s : Finset (Site W (n + 1))}
    (hs : s ∈ transverseDiagonalSubsets a) (k : Fin (n + 1)) :
    amplitudeDrawSize s k * (survivingBlockRows s k).card ≤ 4 * W := by
  let m : ℝ := (survivingBlockRows s k).card
  have hm : 0 < m := by
    dsimp only [m]
    exact_mod_cast survivingBlockRows_card_pos a hs k
  have hmW : m ≤ W := by
    dsimp only [m]
    exact_mod_cast survivingBlockRows_card_le s k
  have hν := three_le_alignedAmplitudeMultiplier a hs k
  have hd : (amplitudeDrawSize s k : ℝ) ≤ alignedAmplitudeMultiplier s k + 1 :=
    (Nat.ceil_lt_add_one (by linarith only [hν] : 0 ≤ alignedAmplitudeMultiplier s k)).le
  have hmul : (alignedAmplitudeMultiplier s k + 1) * m = 3 * (W : ℝ) + m := by
    change (3 * (W : ℝ) / m + 1) * m = _
    rw [add_mul, div_mul_cancel₀ _ hm.ne', one_mul]
  have H : (amplitudeDrawSize s k : ℝ) * m ≤ 4 * (W : ℝ) := by
    calc
      _ ≤ (alignedAmplitudeMultiplier s k + 1) * m := mul_le_mul_of_nonneg_right hd hm.le
      _ = _ := hmul
      _ ≤ _ := by linarith only [hmW]
  dsimp only [m] at H
  exact_mod_cast H

theorem amplitudeChoiceBlock_count_le_surviving (a : Fin W) (c : AlignedMinorChoice a n) (k : Fin (n + 1)) :
    Fintype.card {i : Fin (n + 1) // amplitudeChoiceBlock a c i = k} ≤
      (survivingBlockRows c.1.val k).card := by
  let e := amplitudeChoiceRows a c
  let f (i : {i : Fin (n + 1) // amplitudeChoiceBlock a c i = k}) :
      {r // r ∈ survivingBlockRows c.1.val k} :=
    ⟨(e i.val).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩⟩
  have hi : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    apply e.injective
    have hv : (e i.val).val = (e j.val).val :=
      congrArg (fun r : {r // r ∈ survivingBlockRows c.1.val k} ↦ r.val) h
    exact Subtype.ext hv
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hi

/-- The common denominator's exponent before clearing it to `5W`. -/
noncomputable def amplitudeChoiceDegree (a : Fin W) (c : AlignedMinorChoice a n) (k : Fin (n + 1)) : ℕ :=
  amplitudeDrawSize c.1.val k * Fintype.card {i : Fin (n + 1) // amplitudeChoiceBlock a c i = k}

theorem amplitudeChoiceDegree_le (a : Fin W) (c : AlignedMinorChoice a n) (k : Fin (n + 1)) :
    amplitudeChoiceDegree a c k ≤ 5 * W :=
  ((Nat.mul_le_mul_left _ (amplitudeChoiceBlock_count_le_surviving a c k)).trans
    (amplitudeDrawSize_mul_survivingBlockRows_le a c.1.property k)).trans (by omega)

end NHBandPoisson
