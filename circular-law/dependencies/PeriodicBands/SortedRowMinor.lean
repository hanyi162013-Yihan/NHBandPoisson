module

public import PeriodicBands.GreedyLargeMinor
public import PeriodicBands.GraphVolumeCoordinateCompression
public import BernoulliLinearAlgebra.ThreeBlockMaskComparison

/-! # Sorting selected rows preserves their determinant magnitude -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem injective_fin_tuple_sorted {n k : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f) :
    ∃ r : Fin k ↪o Fin n, ∃ e : Equiv.Perm (Fin k), ∀ i, f i = r (e i) := by
  classical
  let s : Finset (Fin n) := Finset.univ.image f
  have hCard : s.card = k := by
    rw [Finset.card_image_of_injective _ hf]
    exact Finset.card_fin k
  let fs : Fin k → s := fun i => ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hBij : Function.Bijective fs := by
    constructor
    · intro i j h
      exact hf (congrArg Subtype.val h)
    · intro j
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp j.property
      exact ⟨i, Subtype.ext hi⟩
  let ef := Equiv.ofBijective fs hBij
  let er := s.orderIsoOfFin hCard
  refine ⟨s.orderEmbOfFin hCard, ef.trans er.symm.toEquiv, ?_⟩
  intro i
  have h := congrArg Subtype.val (er.apply_symm_apply (ef i))
  exact h.symm

theorem HasLargeRowMinor.ordered {n k : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin k) ℂ}
    (h : HasLargeRowMinor τ A) :
    ∃ r : Fin k ↪o Fin n, τ ^ k ≤ ‖(A.submatrix r id).det‖ := by
  obtain ⟨f, hf, hDet⟩ := h
  obtain ⟨r, e, he⟩ := injective_fin_tuple_sorted f hf
  refine ⟨r, ?_⟩
  have hMatrix : A.submatrix f id = (A.submatrix r id).submatrix e id := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, he]
  have hNorm := BernoulliLinearAlgebra.norm_det_submatrix_equiv_equiv_complex e (Equiv.refl _) (A.submatrix r id)
  rw [hMatrix] at hDet
  exact hDet.trans_eq hNorm

end PeriodicBands
