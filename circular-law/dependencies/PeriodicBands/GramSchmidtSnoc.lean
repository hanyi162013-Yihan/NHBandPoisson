module

public import PeriodicBands.GramSchmidtResidualProjection
public import Mathlib.Algebra.BigOperators.Fin

/-! # Appending a fresh vector preserves all earlier Gram-Schmidt residuals -/

@[expose] public section
noncomputable section
open InnerProductSpace
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem past_vector_span_snoc_castSucc {n : ℕ} (v : Fin n → E) (x : E) (i : Fin n) :
    pastVectorSpan (Fin.snoc v x) i.castSucc = pastVectorSpan v i := by
  apply congrArg (Submodule.span ℂ)
  ext y
  constructor
  · rintro ⟨j, hj, rfl⟩
    let k : Fin n := ⟨j.val, by have := i.isLt; change j.val < i.val at hj; omega⟩
    have hjk : j = k.castSucc := Fin.ext rfl
    refine ⟨k, ?_, ?_⟩
    · exact hj
    · rw [hjk, Fin.snoc_castSucc]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j.castSucc, hj, ?_⟩
    simp only [Fin.snoc_castSucc]

theorem gramSchmidt_snoc_castSucc {n : ℕ} (v : Fin n → E) (x : E) (i : Fin n) :
    gramSchmidt ℂ (Fin.snoc v x) i.castSucc = gramSchmidt ℂ v i := by
  rw [gramSchmidt_eq_past_projection, gramSchmidt_eq_past_projection,
    past_vector_span_snoc_castSucc, Fin.snoc_castSucc]

theorem past_vector_span_snoc_last {n : ℕ} (v : Fin n → E) (x : E) :
    pastVectorSpan (Fin.snoc v x) (Fin.last n) = Submodule.span ℂ (Set.range v) := by
  rw [past_vector_span_prefix]
  congr 1
  ext y
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    change v j = (Fin.snoc v x : Fin (n + 1) → E) j.castSucc
    simp only [Fin.snoc_castSucc]
  · rintro ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    change (Fin.snoc v x : Fin (n + 1) → E) j.castSucc = v j
    simp only [Fin.snoc_castSucc]

theorem gramSchmidt_snoc_last {n : ℕ} (v : Fin n → E) (x : E) :
    gramSchmidt ℂ (Fin.snoc v x) (Fin.last n) =
      (Submodule.span ℂ (Set.range v))ᗮ.starProjection x := by
  rw [gramSchmidt_eq_past_projection, past_vector_span_snoc_last, Fin.snoc_last]

theorem gramSchmidt_inverse_norm_product_snoc {n : ℕ} (v : Fin n → E) (x : E) :
    (∏ i, ‖gramSchmidt ℂ (Fin.snoc v x) i‖⁻¹) =
      (∏ i, ‖gramSchmidt ℂ v i‖⁻¹) * ‖(Submodule.span ℂ (Set.range v))ᗮ.starProjection x‖⁻¹ := by
  rw [Fin.prod_univ_castSucc]
  simp only [gramSchmidt_snoc_castSucc, gramSchmidt_snoc_last]

end PeriodicBands
