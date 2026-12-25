module

public import NHBandPoisson.DeterminantReductions

/-! Extract any set of deterministic transverse diagonal rows at once. -/

@[expose] public section

open scoped BigOperators ComplexConjugate Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

private def permsFixingEquiv (s : Finset I) :
    Equiv.Perm {j : I // j ∉ s} ≃ {σ : Equiv.Perm I // ∀ j ∈ s, σ j = j} :=
  (Equiv.Perm.subtypeEquivSubtypePerm (fun j : I ↦ j ∉ s)).trans
    (Equiv.subtypeEquivRight (fun σ ↦ by
      constructor
      · intro h j hj
        exact h j (not_not_intro hj)
      · intro h j hj
        exact h j (not_not.mp hj)))

private theorem sum_permsFixing (s : Finset I) (f : Equiv.Perm I → ℂ)
    (hf : ∀ σ, (¬ ∀ j ∈ s, σ j = j) → f σ = 0) :
    (∑ σ : Equiv.Perm I, f σ) =
      ∑ σ : Equiv.Perm {j : I // j ∉ s}, f (Equiv.Perm.ofSubtype σ) := by
  classical
  let T : Finset (Equiv.Perm I) := Finset.univ.filter (fun σ ↦ ∀ j ∈ s, σ j = j)
  have hT : ∑ σ ∈ T, f σ = ∑ σ : Equiv.Perm I, f σ := by
    apply Finset.sum_subset (Finset.subset_univ T)
    intro σ _ hσ
    exact hf σ (by simpa [T] using hσ)
  rw [← hT, Finset.sum_subtype (p := fun σ ↦ ∀ j ∈ s, σ j = j) T (fun _ ↦ by simp [T])]
  exact (Equiv.sum_comp (permsFixingEquiv s) (fun σ ↦ f σ.val)).symm

/-- Every selected coordinate row removes its matching column. The remaining
moment is computed on the complementary indices with those rows restricted. -/
theorem determinantMoment_coordinate_subset (M : I → Matrix I I ℂ) (s : Finset I) (c : I → ℂ) :
    determinantMoment (fun j ↦ if j ∈ s then coordinateMoment j (c j) else M j) =
      (∏ j ∈ s, c j) *
        determinantMoment (fun j : {k : I // k ∉ s} ↦ (M j.val).submatrix Subtype.val Subtype.val) := by
  let ε (σ : Equiv.Perm I) : ℂ := (Equiv.Perm.sign σ : ℤ)
  let U (j : I) := if j ∈ s then coordinateMoment j (c j) else M j
  let P (σ τ : Equiv.Perm I) : ℂ := ε σ * conj (ε τ) * ∏ j, U j (σ j) (τ j)
  have hzero (σ τ : Equiv.Perm I) (j : I) (hj : j ∈ s) (h : σ j ≠ j ∨ τ j ≠ j) :
      P σ τ = 0 := by
    have hz : U j (σ j) (τ j) = 0 := by
      rcases h with h | h <;> simp [U, hj, coordinateMoment, h]
    unfold P
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, mul_zero]
  have hσ (σ τ : Equiv.Perm I) (h : ¬ ∀ j ∈ s, σ j = j) : P σ τ = 0 := by
    push Not at h
    obtain ⟨j, hj, hj'⟩ := h
    exact hzero σ τ j hj (.inl hj')
  have hτ (σ τ : Equiv.Perm I) (h : ¬ ∀ j ∈ s, τ j = j) : P σ τ = 0 := by
    push Not at h
    obtain ⟨j, hj, hj'⟩ := h
    exact hzero σ τ j hj (.inr hj')
  change (∑ σ : Equiv.Perm I, ∑ τ : Equiv.Perm I, P σ τ) = _
  rw [sum_permsFixing s (fun σ ↦ ∑ τ, P σ τ)
    (fun σ h ↦ Finset.sum_eq_zero fun τ _ ↦ hσ σ τ h)]
  simp_rw [sum_permsFixing s (P _) (hτ _)]
  unfold determinantMoment
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  have hprod : (∏ j, U j ((Equiv.Perm.ofSubtype σ) j) ((Equiv.Perm.ofSubtype τ) j)) =
      (∏ j ∈ s, c j) * ∏ j : {k : I // k ∉ s}, M j.val (σ j).val (τ j).val := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun j ↦ j ∈ s)]
    congr 1
    · rw [Finset.prod_subtype (p := fun j ↦ j ∈ s) s (fun _ ↦ Iff.rfl)]
      apply Finset.prod_congr rfl
      intro j _
      have hfix (π : Equiv.Perm {k : I // k ∉ s}) : Equiv.Perm.ofSubtype π j.val = j.val :=
        Equiv.Perm.ofSubtype_apply_of_not_mem _ (not_not_intro j.property)
      simp only [hfix, U, ite_eq_left j.property, coordinateMoment, Matrix.of_apply, and_self, ite_true]
    · apply Finset.prod_congr rfl
      intro j _
      rw [Equiv.Perm.ofSubtype_apply_coe, Equiv.Perm.ofSubtype_apply_coe]
      exact congrArg (fun A : Matrix I I ℂ ↦ A (σ j).val (τ j).val) (ite_eq_right j.property)
  simp only [P, hprod, ε, Equiv.Perm.sign_ofSubtype, Matrix.submatrix_apply]
  ring

end NHBandPoisson
