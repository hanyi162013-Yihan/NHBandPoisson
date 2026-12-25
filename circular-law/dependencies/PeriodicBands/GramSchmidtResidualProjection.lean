module

public import PeriodicBands.HadamardRowBound
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Gram-Schmidt residuals are the actual projections away from previously revealed vectors -/

@[expose] public section
noncomputable section
open Module InnerProductSpace
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def pastVectorSpan {n : ℕ} (v : Fin n → E) (i : Fin n) : Submodule ℂ E :=
  Submodule.span ℂ (v '' Set.Iio i)

theorem gramSchmidt_mem_past_orthogonal {n : ℕ} (v : Fin n → E) (i : Fin n) :
    gramSchmidt ℂ v i ∈ (pastVectorSpan v i)ᗮ := by
  let L := (innerSL ℂ (gramSchmidt ℂ v i)).toLinearMap
  have hLe : Submodule.span ℂ (gramSchmidt ℂ v '' Set.Iio i) ≤ L.ker := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨j, hj, rfl⟩ := hx
    change inner ℂ (gramSchmidt ℂ v i) (gramSchmidt ℂ v j) = 0
    exact gramSchmidt_orthogonal ℂ v (ne_of_gt hj)
  rw [span_gramSchmidt_Iio] at hLe
  exact (Submodule.mem_orthogonal' _ _).mpr (fun x hx => hLe hx)

theorem gramSchmidt_removed_part_mem_past {n : ℕ} (v : Fin n → E) (i : Fin n) :
    v i - gramSchmidt ℂ v i ∈ pastVectorSpan v i := by
  rw [gramSchmidt_def, sub_sub_cancel]
  apply Submodule.sum_mem
  intro j hj
  have hj' : j < i := Finset.mem_Iio.mp hj
  have hGs : gramSchmidt ℂ v j ∈ pastVectorSpan v i :=
    Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iio.mpr hj')) (gramSchmidt_mem_span ℂ v le_rfl)
  have hSingleton : ℂ ∙ gramSchmidt ℂ v j ≤ pastVectorSpan v i :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hGs
  exact hSingleton ((ℂ ∙ gramSchmidt ℂ v j).starProjection_apply_mem (v i))

theorem gramSchmidt_eq_past_projection {n : ℕ} (v : Fin n → E) (i : Fin n) :
    gramSchmidt ℂ v i = (pastVectorSpan v i)ᗮ.starProjection (v i) := by
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal (gramSchmidt_mem_past_orthogonal v i)
  rw [Submodule.orthogonal_orthogonal]
  exact gramSchmidt_removed_part_mem_past v i

theorem past_vector_span_prefix {n : ℕ} (v : Fin n → E) (i : Fin n) :
    pastVectorSpan v i = Submodule.span ℂ (Set.range (fun j : Fin i.val => v ⟨j.val, by omega⟩)) := by
  have hImage : v '' Set.Iio i = Set.range (fun j : Fin i.val => v ⟨j.val, by omega⟩) := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j.val, hj⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨j.val, by omega⟩, j.isLt, rfl⟩
  exact congrArg (Submodule.span ℂ) hImage

theorem past_vector_span_finrank {n : ℕ} (v : Fin n → E) (hV : LinearIndependent ℂ v) (i : Fin n) :
    finrank ℂ (pastVectorSpan v i) = i.val := by
  rw [past_vector_span_prefix]
  have hPrefix : LinearIndependent ℂ (fun j : Fin i.val => v ⟨j.val, by omega⟩) :=
    hV.comp (fun j : Fin i.val => (⟨j.val, by omega⟩ : Fin n))
      (by
        intro a b h
        apply Fin.ext
        exact congrArg (fun q : Fin n => q.val) h)
  simpa only [Fintype.card_fin] using finrank_span_eq_card hPrefix

end PeriodicBands
