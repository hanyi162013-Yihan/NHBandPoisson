module

public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # An actual image right inverse and the exact kernel remainder -/

@[expose] public section
noncomputable section
open Module
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {E F G : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]

theorem exists_linear_image_kernel_split (X : E →ₗ[ℂ] F) :
    ∃ R : X.range →ₗ[ℂ] E, ∃ K : E →ₗ[ℂ] X.ker,
      X.rangeRestrict ∘ₗ R = LinearMap.id ∧
      (∀ v, R (X.rangeRestrict v) + (K v : E) = v) ∧
      finrank ℂ X.ker + finrank ℂ X.range = finrank ℂ E := by
  obtain ⟨R, hR⟩ := X.rangeRestrict.exists_rightInverse_of_surjective X.range_rangeRestrict
  let K₀ : E →ₗ[ℂ] E := LinearMap.id - R ∘ₗ X.rangeRestrict
  have hKernel : ∀ v, K₀ v ∈ X.ker := by
    intro v
    have h := congrArg (fun y : X.range => (y : F)) (LinearMap.congr_fun hR (X.rangeRestrict v))
    change X (R (X.rangeRestrict v)) = X v at h
    change X (v - R (X.rangeRestrict v)) = 0
    rw [map_sub, h, sub_self]
  let K := K₀.codRestrict X.ker hKernel
  refine ⟨R, K, hR, ?_, ?_⟩
  · intro v
    change R (X.rangeRestrict v) + (v - R (X.rangeRestrict v)) = v
    abel
  · exact (add_comm _ _).trans X.finrank_range_add_finrank_ker

theorem image_kernel_nuisance_rank_budget (X : E →ₗ[ℂ] F) (Q : E →ₗ[ℂ] G) :
    finrank ℂ (Q ∘ₗ X.ker.subtype).range + finrank ℂ X.range ≤ finrank ℂ E := by
  have hRank := LinearMap.finrank_range_le (Q ∘ₗ X.ker.subtype)
  have hDim := X.finrank_range_add_finrank_ker
  omega

end PeriodicBands
