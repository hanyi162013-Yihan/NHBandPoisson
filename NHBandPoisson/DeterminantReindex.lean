module

public import NHBandPoisson.DeterminantReductions
public import NHBandPoisson.DeterminantBlocks

/-! Relabel rows and columns independently in the squared determinant moment. -/

@[expose] public section

open scoped BigOperators ComplexConjugate Matrix

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A column permutation contributes a sign and its conjugate, which cancel. -/
theorem determinantMoment_permute_cols (M : I → Matrix I I ℂ) (e : Equiv.Perm I) :
    determinantMoment (fun i ↦ (M i).submatrix e e) = determinantMoment M := by
  let ε (σ : Equiv.Perm I) : ℂ := (Equiv.Perm.sign σ : ℤ)
  let P (σ τ : Equiv.Perm I) : ℂ := ε σ * conj (ε τ) * ∏ i, M i (σ i) (τ i)
  change (∑ σ : Equiv.Perm I, ∑ τ : Equiv.Perm I,
    ε σ * conj (ε τ) * ∏ i, M i (e (σ i)) (e (τ i))) = ∑ σ, ∑ τ, P σ τ
  rw [← Equiv.sum_comp (Equiv.mulLeft e) (fun σ ↦ ∑ τ, P σ τ)]
  apply Finset.sum_congr rfl
  intro σ _
  change _ = ∑ τ, P (e * σ) τ
  rw [← Equiv.sum_comp (Equiv.mulLeft e) (P (e * σ))]
  apply Finset.sum_congr rfl
  intro τ _
  have he : ε e * conj (ε e) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [ε, h]
  have hε (p : Equiv.Perm I) : ε (e * p) = ε e * ε p := by simp [ε, map_mul]
  change ε σ * conj (ε τ) * (∏ i, M i (e (σ i)) (e (τ i))) = P (e * σ) (e * τ)
  unfold P
  simp only [hε, Equiv.Perm.mul_apply, map_mul]
  have h : ε e * ε σ * (conj (ε e) * conj (ε τ)) =
      (ε e * conj (ε e)) * (ε σ * conj (ε τ)) := by ring
  rw [h, he, one_mul]

/-- Relabel the common index type of all rows and columns. -/
theorem determinantMoment_reindex (M : I → Matrix I I ℂ) (e : J ≃ I) :
    determinantMoment (fun j ↦ (M (e j)).submatrix e e) = determinantMoment M := by
  let εI (σ : Equiv.Perm I) : ℂ := (Equiv.Perm.sign σ : ℤ)
  let εJ (σ : Equiv.Perm J) : ℂ := (Equiv.Perm.sign σ : ℤ)
  let P (σ τ : Equiv.Perm I) : ℂ := εI σ * conj (εI τ) * ∏ i, M i (σ i) (τ i)
  change (∑ σ : Equiv.Perm J, ∑ τ : Equiv.Perm J,
      εJ σ * conj (εJ τ) * ∏ j, M (e j) (e (σ j)) (e (τ j))) = ∑ σ, ∑ τ, P σ τ
  rw [← Equiv.sum_comp (e.permCongr : Equiv.Perm J ≃ Equiv.Perm I) (fun σ ↦ ∑ τ, P σ τ)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Equiv.sum_comp (e.permCongr : Equiv.Perm J ≃ Equiv.Perm I) (P (e.permCongr σ))]
  apply Finset.sum_congr rfl
  intro τ _
  have hσ (π : Equiv.Perm J) : εI (e.permCongr π) = εJ π := by
    unfold εI εJ
    rw [Equiv.Perm.sign_permCongr]
  unfold P
  rw [hσ, hσ]
  congr 1
  rw [← Equiv.prod_comp e]
  simp

/-- Reindex the rows and columns with separate bijections. -/
theorem determinantMoment_separate_reindex (M : I → Matrix I I ℂ) (er ec : J ≃ I) :
    determinantMoment (fun j ↦ (M (er j)).submatrix ec ec) = determinantMoment M := by
  let p : Equiv.Perm I := ec.symm.trans er
  have h : (fun j ↦ (M (er j)).submatrix ec ec) =
      (fun j ↦ ((M ∘ p) (ec j)).submatrix ec ec) := by
    funext j
    dsimp [Function.comp, p]
    rw [ec.symm_apply_apply]
  rw [h]
  rw [determinantMoment_reindex, determinantMoment_permute_rows]

end NHBandPoisson
