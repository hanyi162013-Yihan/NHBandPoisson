module

public import NHBandPoisson.SchurGapBlocks

/-! Only the endpoint blocks of a gap survive its sparse joining factors. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

theorem sum_eq_sum_embedding_of_zero_off_range {I J A : Type*} [Fintype I] [Fintype J]
    [AddCommMonoid A] (e : I ↪ J) (f : J → A) (h : ∀ j ∉ Set.range e, f j=0) :
    (∑ j, f j) = ∑ i, f (e i) := by
  classical
  let s := Finset.univ.map e
  have hs : ∀ j, j∉s → f j=0 := by
    intro j hj
    apply h
    rintro ⟨i,rfl⟩
    exact hj (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  calc
    _ = ∑ j ∈ s, f j := (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ hs j hj)).symm
    _ = _ := Finset.sum_map _ _ _

/-- The Schur term through a gap uses only the submatrix joining the two
boundary site sets selected by its incident bonds. -/
theorem schurGap_mul_eq_boundary {I J G L R F : Type*} [Fintype G] [Fintype L] [Fintype R]
    [Semiring F] (B : Matrix I G F) (D : Matrix G G F) (C : Matrix G J F)
    (eL : L ↪ G) (eR : R ↪ G)
    (hB : ∀ j ∉ Set.range eL, ∀ i, B i j=0) (hC : ∀ i ∉ Set.range eR, ∀ j, C i j=0) :
    B*D*C = B.submatrix id eL*D.submatrix eL eR*C.submatrix eR id := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  rw [sum_eq_sum_embedding_of_zero_off_range eR (fun u ↦ (B*D) i u*C u j)
    (fun u hu ↦ by rw [hC u hu j,mul_zero])]
  apply Finset.sum_congr rfl
  intro r _
  rw [Matrix.submatrix_apply]
  congr 1
  rw [Matrix.mul_apply,Matrix.mul_apply]
  rw [sum_eq_sum_embedding_of_zero_off_range eL (fun u ↦ B i u*D u (eR r))
    (fun u hu ↦ by rw [hB u hu i,zero_mul])]
  rfl

end NHBandPoisson
