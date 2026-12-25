module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Interval.Finset.Fin

/-! # Dimension and support of spans of orthonormal coordinates -/

@[expose] public section
noncomputable section
open Module Submodule
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι]

def orthonormalCoordinateSubspace (b : OrthonormalBasis ι ℂ E) (s : Finset ι) : Submodule ℂ E :=
  Submodule.span ℂ (b '' (s : Set ι))

theorem orthonormal_coordinate_subspace_finrank (b : OrthonormalBasis ι ℂ E) (s : Finset ι) :
    finrank ℂ (orthonormalCoordinateSubspace b s) = s.card := by
  have hRange : Set.range (fun i : s => b i) = b '' (s : Set ι) := by
    ext x
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have h := finrank_span_eq_card (b.toBasis.linearIndependent.comp (fun i : s => i.val) Subtype.val_injective)
  change finrank ℂ (Submodule.span ℂ (Set.range (fun i : s => b i))) = Fintype.card s at h
  rw [hRange] at h
  simpa only [orthonormalCoordinateSubspace, Fintype.card_coe] using h

theorem orthonormal_coordinate_subspace_repr_zero (b : OrthonormalBasis ι ℂ E)
    (s : Finset ι) {x : E} (hx : x ∈ orthonormalCoordinateSubspace b s) (j : ι) (hj : j ∉ s) :
    b.repr x j = 0 := by
  have hx' : x ∈ Submodule.span ℂ (b.toBasis '' (s : Set ι)) := hx
  have hSupport := b.toBasis.repr_support_subset_of_mem_span (s : Set ι) hx'
  have hNot : j ∉ (b.toBasis.repr x).support := fun h => hj (hSupport h)
  have hZero := Finsupp.notMem_support_iff.mp hNot
  simpa only [b.coe_toBasis_repr_apply] using hZero

theorem subspace_intersection_contains_nonzero (P Q : Submodule ℂ E)
    (hDim : finrank ℂ E < finrank ℂ P + finrank ℂ Q) :
    ∃ x : E, x ∈ P ∧ x ∈ Q ∧ x ≠ 0 := by
  have hInf : P ⊓ Q ≠ ⊥ := by
    intro hZero
    have h := Submodule.finrank_sup_add_finrank_inf_eq P Q
    rw [hZero, finrank_bot, add_zero] at h
    have hLe := Submodule.finrank_le (P ⊔ Q)
    omega
  obtain ⟨x, hx, hx0⟩ := (P ⊓ Q).ne_bot_iff.mp hInf
  exact ⟨x, hx.1, hx.2, hx0⟩

theorem two_bases_common_coordinate_vector {n : ℕ} (a b : OrthonormalBasis (Fin n) ℂ E)
    (hDim : finrank ℂ E = n) (i : Fin n) :
    ∃ x : E, x ≠ 0 ∧ (∀ j : Fin n, i < j → a.repr x j = 0) ∧
      (∀ j : Fin n, j < i → b.repr x j = 0) := by
  obtain ⟨x, hxA, hxB, hx0⟩ := subspace_intersection_contains_nonzero
    (orthonormalCoordinateSubspace a (Finset.Iic i))
    (orthonormalCoordinateSubspace b (Finset.Ici i)) (by
      rw [orthonormal_coordinate_subspace_finrank, orthonormal_coordinate_subspace_finrank, hDim,
        Fin.card_Iic, Fin.card_Ici]
      omega)
  refine ⟨x, hx0, ?_, ?_⟩
  · intro j hj
    exact orthonormal_coordinate_subspace_repr_zero a _ hxA j (by simpa using not_le.mpr hj)
  · intro j hj
    exact orthonormal_coordinate_subspace_repr_zero b _ hxB j (by simpa using not_le.mpr hj)

end PeriodicBands
