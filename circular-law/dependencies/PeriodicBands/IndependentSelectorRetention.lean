module

public import PeriodicBands.SelectedFairSmallBall

/-! # Retaining a positive fraction of independent selected coordinates

For the scalar O(k^-1/2) estimate, the elementary O(k^-1) Chebyshev
selector error suffices. No exponential selector-tail bound is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem sampledMass_one_eq_selected_card {ι : Type*} [Fintype ι] (σ : ι → Bool) :
    EllipticLaw.sampledMass (fun _ : ι => (1 : ℝ)) σ = (selectedCoordinateSet σ).card := by
  simpa [selectedCoordinateSet, EllipticLaw.sampledSubset] using EllipticLaw.sampledMass_const (ι := ι) 1 σ

theorem independent_selector_retention {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : unitInterval) (hp : 0 < (p : ℝ)) :
    (EllipticLaw.subsetSamplingMeasure p).real
      {σ : ι → Bool | ((selectedCoordinateSet σ).card : ℝ) < (p : ℝ) * Fintype.card ι / 2} ≤
      4 * (1 - (p : ℝ)) / ((p : ℝ) * Fintype.card ι) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hδ : 0 < (p : ℝ) * Fintype.card ι / 2 := by positivity
  have hCheb := EllipticLaw.sampledMass_chebyshev p (fun _ : ι => (1 : ℝ)) hδ
  have hsub : {σ : ι → Bool | ((selectedCoordinateSet σ).card : ℝ) < (p : ℝ) * Fintype.card ι / 2} ⊆
      {σ | (p : ℝ) * Fintype.card ι / 2 ≤
        |EllipticLaw.sampledMass (fun _ : ι => (1 : ℝ)) σ - (p : ℝ) * ∑ _ : ι, (1 : ℝ)|} := by
    intro σ hσ
    change ((selectedCoordinateSet σ).card : ℝ) < (p : ℝ) * Fintype.card ι / 2 at hσ
    simp only [sampledMass_one_eq_selected_card, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, Set.mem_setOf_eq]
    apply le_trans _ (neg_le_abs _)
    linarith
  apply (measureReal_mono (μ := EllipticLaw.subsetSamplingMeasure p)
    (h₂ := measure_ne_top _ _) hsub).trans
  convert hCheb using 1
  simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp
  <;> ring

end PeriodicBands
