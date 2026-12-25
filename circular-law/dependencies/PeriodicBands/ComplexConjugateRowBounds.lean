module

public import PeriodicBands.ComplexPhysicalRow
public import PeriodicBands.ComplexEntryConjugation

/-! # One row-bound constant works for the original complex family and its conjugates -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4
open scoped ComplexConjugate
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

theorem centered_unit_law_eq_of_measure_eq (L G : CenteredUnitLaw) (h : L.law = G.law) : L = G := by
  cases L
  cases G
  cases h
  rfl

theorem conjugate_complex_entry_law_involutive (L : CenteredUnitLaw) :
    conjugateComplexEntryLaw (conjugateComplexEntryLaw L) = L := by
  apply centered_unit_law_eq_of_measure_eq
  change Measure.map (starRingEnd ℂ) (Measure.map (starRingEnd ℂ) L.law) = L.law
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have hId : (fun z : ℂ => conj (conj z)) = id := funext (fun z => Complex.conj_conj z)
  change Measure.map (fun z : ℂ => conj (conj z)) L.law = L.law
  rw [hId, Measure.map_id]

theorem ComplexWeightedOrthogonalRowBound.mono {F : Type*} {laws : F → CenteredUnitLaw}
    {ell L a b : ℝ} (hSmall : ComplexWeightedOrthogonalRowBound laws ell L a) (hba : b ≤ a) :
    ComplexWeightedOrthogonalRowBound laws ell L b := by
  intro w tags θ hθ D R hR r hr
  have hSub : {x : Fin w → ℂ | ‖R (WithLp.toLp 2 (fun j => θ j * x j + D j))‖ < b * Real.sqrt (r : ℝ)} ⊆
      {x : Fin w → ℂ | ‖R (WithLp.toLp 2 (fun j => θ j * x j + D j))‖ < a * Real.sqrt (r : ℝ)} := by
    intro x hx
    exact hx.trans_le (mul_le_mul_of_nonneg_right hba (Real.sqrt_nonneg _))
  apply ((measureReal_mono (μ := Measure.pi (fun j => (laws (tags j)).law))
    (h₂ := measure_ne_top _ _) hSub).trans (hSmall w tags θ hθ D R hR r hr)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right hba (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
  linarith

theorem finite_family_complex_original_and_conjugate_row_bounds
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ a : ℝ, 0 < a ∧ ComplexWeightedOrthogonalRowBound laws ell L a ∧
      ComplexWeightedOrthogonalRowBound (fun f => conjugateComplexEntryLaw (laws f)) ell L a := by
  obtain ⟨a, ha, hOriginal⟩ := finite_family_complex_weighted_orthogonal_row_bound laws hell hL
  obtain ⟨b, hb, hConjugate⟩ := finite_family_complex_weighted_orthogonal_row_bound
    (fun f => conjugateComplexEntryLaw (laws f)) hell hL
  exact ⟨min a b, lt_min ha hb, hOriginal.mono (min_le_left _ _), hConjugate.mono (min_le_right _ _)⟩

end PeriodicBands
