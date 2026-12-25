module

public import PeriodicBands.CoordinateExteriorFrame

/-! # The actual complex compound of a diagonal matrix is diagonal in the ordered-minor basis -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra Set.powersetCard
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

theorem compound_diagonal_matrix {d : ℕ} (r : ℕ) (v : Fin d → ℂ) :
    compound r (Matrix.diagonal v) =
      Matrix.diagonal (fun I : Set.powersetCard (Fin d) r => ∏ j : Fin r, v (ofFinEmbEquiv.symm I j)) := by
  ext I J
  rw [compound_apply]
  unfold minor
  by_cases h : I = J
  · subst J
    rw [Matrix.submatrix_diagonal _ _ (ofFinEmbEquiv.symm I).injective, Matrix.det_diagonal, Matrix.diagonal_apply_eq]
    rfl
  · rw [Matrix.diagonal_apply_ne _ h]
    obtain ⟨x, hxI, hxJ⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne I J).mp h
    have hxRange : x ∈ Set.range (ofFinEmbEquiv.symm I) := (mem_range_ofFinEmbEquiv_symm_iff_mem I x).mpr hxI
    obtain ⟨i, hi⟩ := hxRange
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    have hNot : ofFinEmbEquiv.symm I i ≠ ofFinEmbEquiv.symm J j := by
      intro hij
      apply hxJ
      apply (mem_range_ofFinEmbEquiv_symm_iff_mem J x).mp
      exact ⟨j, hij.symm.trans hi⟩
    exact Matrix.diagonal_apply_ne v hNot

end PeriodicBands
