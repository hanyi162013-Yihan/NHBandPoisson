module

public import NHBandPoisson.ExpandedFarColumnWindow

/-! Section 7, equation (7.5), far regime. Explicit first moments
for the periodic resolvent column and the coupled ordinary subpath,
uniform in all lengths. -/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ENNReal

namespace NHBandPoisson

/-- The untruncated error norm is integrable. After division by the
square root of the bandwidth its mean has exponential decay, up to
a fixed power of the bandwidth. -/
theorem expandedFarColumn_equation_7_5 :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ C > 0,
    ∀ W L r n s : ℕ, 1 ≤ W → 1 ≤ r → ∀ h : s+n ≤ L,
    ∀ i : Site W n, 3*r ≤ i.1.val → i.1.val+3*r < n → ∀ w ∈ bulk δ,
    let e := boxIntervalSiteEmbedding W s h
    let F (X : BandMatrix W L) := ‖revisedCoreWindow i.1
      (revisedCoreColumn X w (e i) ∘ e -
        revisedCoreColumn ((cutPeriodicWrap X).submatrix e e) w i)‖
    Integrable F (matrixLaw W L) ∧
      (∫ X, F X ∂matrixLaw W L) / Real.sqrt W ≤ C*(W:ℝ)^40*Real.exp (-d*(r:ℝ)/W) := by
  intro δ hδ hδ'
  obtain ⟨d,hd,C,hC,h⟩ := expandedFarColumn_ring_interval δ hδ hδ'
  refine ⟨d,hd,C,hC,?_⟩
  intro W L r n s hW hr hs i hi hi' w hw e
  exact revisedCoreWindowGap_mean hW _ e i w
    ((continuous_cutPeriodicWrap W L).matrix_submatrix e e).measurable (by positivity)
    (h W L r n s hW hr hs i hi hi' w hw)

/-- Form for an arbitrary leaf of the paper's path partition. -/
theorem expandedFarColumn_leaf :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ C > 0,
    ∀ W L r : ℕ, 1 ≤ W → 1 ≤ r →
    ∀ (P : OpenPathPartition L) (j : P.Leaf) (i : Site W (P.leafLength j)),
    3*r ≤ i.1.val → i.1.val+3*r < P.leafLength j → ∀ w ∈ bulk δ,
    (∫⁻ X, ENNReal.ofReal (revisedCoreDifference P j i w X) ∂matrixLaw W L) ≤
      ENNReal.ofReal (C*(W:ℝ)^40*Real.exp (-d*(r:ℝ)/W)) := by
  intro δ hδ hδ'
  obtain ⟨d,hd,C,hC,h⟩ := expandedFarColumn_ring_interval δ hδ hδ'
  refine ⟨d,hd,C,hC,?_⟩
  intro W L r hW hr P j i hi hi' w hw
  simp_rw [revisedCoreDifference_eq_window]
  exact h W L r _ _ hW hr (P.leafStart_add_leafLength_le j) i hi hi' w hw

/-- The real first moment of the normalized difference on each leaf. -/
theorem expandedFarColumn_leaf_mean :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ C > 0,
    ∀ W L r : ℕ, 1 ≤ W → 1 ≤ r →
    ∀ (P : OpenPathPartition L) (j : P.Leaf) (i : Site W (P.leafLength j)),
    3*r ≤ i.1.val → i.1.val+3*r < P.leafLength j → ∀ w ∈ bulk δ,
    Integrable (revisedCoreDifference P j i w) (matrixLaw W L) ∧
      (∫ X, revisedCoreDifference P j i w X ∂matrixLaw W L) ≤
        C*(W:ℝ)^40*Real.exp (-d*(r:ℝ)/W) := by
  intro δ hδ hδ'
  obtain ⟨d,hd,C,hC,h⟩ := expandedFarColumn_equation_7_5 δ hδ hδ'
  refine ⟨d,hd,C,hC,?_⟩
  intro W L r hW hr P j i hi hi' w hw
  obtain ⟨hI,hM⟩ := h W L r _ _ hW hr (P.leafStart_add_leafLength_le j) i hi hi' w hw
  rw [show revisedCoreDifference P j i w = fun X ↦
    ‖revisedCoreWindow i.1 (revisedCoreResidual P j i w X)‖ / Real.sqrt W from
      funext (revisedCoreDifference_eq_window P j i w),integral_div]
  exact ⟨hI.div_const _,hM⟩

end NHBandPoisson
