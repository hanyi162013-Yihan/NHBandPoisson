module

public import NHBandPoisson.RevisedCorePowerLeaf

/-! A single nonwrapping interval is a leaf between two possibly empty
segments. The crude moment bound for finitely many small bandwidths
is absorbed into the polynomial remainder alone. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n L r s : ℕ}

/-- The difference of resolvent columns in the three-block window of
the source, normalized by the square root of the bandwidth. -/
def revisedCoreWindowGap (e : Site W n ↪ Site W L) (i : Site W n) (w : ℂ)
    (X : BandMatrix W L) (Q : BandMatrix W n) :=
  ‖revisedCoreWindow i.1 (revisedCoreColumn X w (e i) ∘ e - revisedCoreColumn Q w i)‖ /
    Real.sqrt W

theorem revisedCore_power_leaf :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ C ≥ 0, ∀ K : ℕ, ∃ B ≥ 0,
    ∀ W L r : ℕ, 1 ≤ W → L ≤ W^2 → W ≤ r →
    ∀ (P : OpenPathPartition L) (j : P.Leaf) (i : Site W (P.leafLength j)),
    3*r ≤ i.1.val → i.1.val+3*r < P.leafLength j → ∀ w ∈ bulk δ,
    (∫⁻ X, ENNReal.ofReal (revisedCoreDifference P j i w X) ∂matrixLaw W L) ≤
      ENNReal.ofReal (C * Real.exp (-d*(r:ℝ)/W) + B/(W:ℝ)^K) := by
  intro δ hδ hδ'
  obtain ⟨d,hd,C,hC,h⟩ := revisedCore_large_leaf δ hδ hδ'
  refine ⟨d,hd,C,hC,?_⟩
  intro K
  obtain ⟨M,hM⟩ := h K
  have h₀ := revisedCoreCrude_pos
  let B := max C (revisedCoreCrude * (M:ℝ)^K)
  refine ⟨B,hC.trans (le_max_left _ _),?_⟩
  intro W L r hW hL hr P j i hi hi' w hw
  rcases le_total M W with hmw|hwm
  · refine (hM W L r hmw hW hL hr P j i hi hi' w hw).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [revisedCorePowerTolerance,mul_add,← mul_div_assoc,mul_one]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · refine (revisedCore_leaf_crude hW P j i w).trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ (by positivity)).mpr ?_)
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg W) (by exact_mod_cast hwm : (W:ℝ) ≤ M) K) h₀.le)
      (le_max_right _ _)

theorem revisedCore_power_ring_interval :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ C ≥ 0, ∀ K : ℕ, ∃ B ≥ 0,
    ∀ W L r n s : ℕ, 1 ≤ W → L ≤ W^2 → W ≤ r → ∀ h : s+n ≤ L,
    ∀ i : Site W n, 3*r ≤ i.1.val → i.1.val+3*r < n → ∀ w ∈ bulk δ,
    let e := boxIntervalSiteEmbedding W s h
    (∫⁻ X, ENNReal.ofReal (revisedCoreWindowGap e i w X
      ((cutPeriodicWrap X).submatrix e e)) ∂matrixLaw W L) ≤
      ENNReal.ofReal (C * Real.exp (-d*(r:ℝ)/W) + B/(W:ℝ)^K) := by
  intro δ hδ hδ'
  obtain ⟨d,hd,C,hC,h⟩ := revisedCore_power_leaf δ hδ hδ'
  refine ⟨d,hd,C,hC,?_⟩
  intro K
  obtain ⟨B,hB,hK⟩ := h K
  refine ⟨B,hB,?_⟩
  intro W L r n s hW hL hr hs i hi hi' w hw
  obtain ⟨u,rfl⟩ : ∃ u, L = s+(n+u) := ⟨L-(s+n),by omega⟩
  let P := OpenPathPartition.split s (.split n (.single u))
  let j : P.Leaf := Sum.inr (Sum.inl ())
  have hh := hK W _ r hW hL hr P j i hi hi' w hw
  refine le_trans (lintegral_mono ?_) hh
  intro X
  exact le_of_eq (congrArg ENNReal.ofReal (revisedCoreDifference_eq_window P j i w X).symm)

end NHBandPoisson
