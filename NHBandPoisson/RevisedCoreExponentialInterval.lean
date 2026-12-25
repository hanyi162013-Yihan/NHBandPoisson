module

public import NHBandPoisson.RevisedCoreExponentialLeaf
public import NHBandPoisson.RevisedCorePowerComparison

/-! Uniform exponential comparison for all positive widths, including
small distances. For r < W the exponential is bounded away from zero.
For bounded W the same applies because r ≤ W². -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem revisedCore_exponential_leaf :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ C ≥ 0,
    ∀ W L r : ℕ, 1 ≤ W → L ≤ W^2 →
    ∀ (P : OpenPathPartition L) (j : P.Leaf) (i : Site W (P.leafLength j)),
    3*r ≤ i.1.val → i.1.val+3*r < P.leafLength j → ∀ w ∈ bulk δ,
    (∫⁻ X, ENNReal.ofReal (revisedCoreDifference P j i w X) ∂matrixLaw W L) ≤
      ENNReal.ofReal (C * Real.exp (-d*(r:ℝ)/W)) := by
  intro δ hδ hδ'
  obtain ⟨d,hd,C,hC,h⟩ := revisedCore_exponential_large_leaf hδ hδ'
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  let R := (M:ℝ)+1
  let D := max C (revisedCoreCrude * Real.exp (d*R))
  have hD := (le_max_left C (revisedCoreCrude * Real.exp (d*R)))
  refine ⟨d,hd,D,hC.trans hD,?_⟩
  intro W L r hW hL P j i hi hi' w hw
  by_cases h : M ≤ W ∧ W ≤ r
  · exact (hM W h.1 L r hL h.2 P j i hi hi' w hw).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le))
  have hwp : 0 < (W:ℝ) := by positivity
  have hl := P.leafStart_add_leafLength_le j
  have hr : (r:ℝ) ≤ R*W := by
    by_cases hmw : M ≤ W
    · have h₁ : (r:ℝ) ≤ W := by exact_mod_cast (show r ≤ W by omega)
      exact h₁.trans (le_mul_of_one_le_left hwp.le (by unfold R; simp))
    · have h₁ : (r:ℝ) ≤ (W:ℝ)^2 := by exact_mod_cast (show r ≤ W^2 by omega)
      rw [sq] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_right
        ((by exact_mod_cast (show W ≤ M by omega) : (W:ℝ) ≤ M).trans
          (le_add_of_nonneg_right zero_le_one)) hwp.le)
  have h₀ : 1 ≤ Real.exp (d*R) * Real.exp (-d*(r:ℝ)/W) := by
    rw [← Real.exp_add,Real.one_le_exp_iff]
    field_simp
    linarith [mul_le_mul_of_nonneg_left hr hd.le]
  refine (revisedCore_leaf_crude hW P j i w).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ revisedCoreCrude * (Real.exp (d*R) * Real.exp (-d*(r:ℝ)/W)) :=
      le_mul_of_one_le_right revisedCoreCrude_pos.le h₀
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

theorem revisedCore_exponential_ring_interval :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ C ≥ 0,
    ∀ W L r n s : ℕ, 1 ≤ W → L ≤ W^2 → ∀ h : s+n ≤ L,
    ∀ i : Site W n, 3*r ≤ i.1.val → i.1.val+3*r < n → ∀ w ∈ bulk δ,
    let e := boxIntervalSiteEmbedding W s h
    (∫⁻ X, ENNReal.ofReal (revisedCoreWindowGap e i w X
      ((cutPeriodicWrap X).submatrix e e)) ∂matrixLaw W L) ≤
      ENNReal.ofReal (C * Real.exp (-d*(r:ℝ)/W)) := by
  intro δ hδ hδ'
  obtain ⟨d,hd,C,hC,h⟩ := revisedCore_exponential_leaf δ hδ hδ'
  refine ⟨d,hd,C,hC,?_⟩
  intro W L r n s hW hL hs i hi hi' w hw
  obtain ⟨u,rfl⟩ : ∃ u, L = s+(n+u) := ⟨L-(s+n),by omega⟩
  let P := OpenPathPartition.split s (.split n (.single u))
  let j : P.Leaf := Sum.inr (Sum.inl ())
  have hh := h W _ r hW hL P j i hi hi' w hw
  refine le_trans (lintegral_mono ?_) hh
  intro X
  exact le_of_eq (congrArg ENNReal.ofReal (revisedCoreDifference_eq_window P j i w X).symm)

end NHBandPoisson

