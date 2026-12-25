module

public import NHBandPoisson.PathAssignment
public import NHBandPoisson.DeterminantLabelBlocks
public import NHBandPoisson.AlignedMinorExpansion
public import NHBandPoisson.EdgeSparseComparison

/-! Factor a deleted-bond minor using the unique assignment of edges to blocks. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

variable {n : ℕ}

/-- Each selected row must go to a remaining edge incident to its block. -/
def DeletedBondMatching (block : Fin n → Fin (n + 1)) (e : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, block i = e.succAbove (σ i) ∨ block i = finRotate (n + 1) (e.succAbove (σ i))

/-- Every feasible matching assigns each retained edge to the same block. -/
theorem deletedBondMatching_labels_eq (block : Fin n → Fin (n + 1)) (e : Fin (n + 1))
    {σ τ : Equiv.Perm (Fin n)} (hσ : DeletedBondMatching block e σ)
    (hτ : DeletedBondMatching block e τ) : block ∘ σ.symm = block ∘ τ.symm := by
  apply deletedCycleAssignment_eq_of_vertexMultiplicity e
  · intro j
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hσ (σ.symm j)
  · intro j
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hτ (τ.symm j)
  · intro k
    exact (Equiv.sum_comp σ.symm (fun i ↦ if block i = k then (1 : ℕ) else 0)).trans
      (Equiv.sum_comp τ.symm (fun i ↦ if block i = k then (1 : ℕ) else 0)).symm

private theorem deletedBond_bad_entry_zero (A : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (block : Fin n → Fin (n + 1)) (e : Fin (n + 1))
    (hz : ∀ k i j, i ∉ ({k, (finRotate (n + 1)).symm k} : Finset (Fin (n + 1))) ∨
      j ∉ ({k, (finRotate (n + 1)).symm k} : Finset (Fin (n + 1))) → A k i j = 0)
    (i j k : Fin n) (h : ¬(block i = e.succAbove j ∨ block i = finRotate (n + 1) (e.succAbove j)) ∨
      ¬(block i = e.succAbove k ∨ block i = finRotate (n + 1) (e.succAbove k))) :
    deleteEdgeMoments (A ∘ block) e i j k = 0 := by
  apply hz (block i)
  simpa only [Finset.mem_insert, Finset.mem_singleton, incident_iff_endpoint] using h

/-- An infeasible row assignment has a zero mixed minor. -/
theorem determinantMoment_deletedBond_eq_zero_of_no_matching
    (A : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (block : Fin n → Fin (n + 1)) (e : Fin (n + 1))
    (hz : ∀ k i j, i ∉ ({k, (finRotate (n + 1)).symm k} : Finset (Fin (n + 1))) ∨
      j ∉ ({k, (finRotate (n + 1)).symm k} : Finset (Fin (n + 1))) → A k i j = 0)
    (h : ¬ ∃ σ, DeletedBondMatching block e σ) :
    determinantMoment (deleteEdgeMoments (A ∘ block) e) = 0 := by
  unfold determinantMoment
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨i, hi⟩ := not_forall.mp (show ¬ DeletedBondMatching block e σ from fun hs ↦ h ⟨σ, hs⟩)
  apply Finset.sum_eq_zero
  intro τ _
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (deletedBond_bad_entry_zero A block e hz i (σ i) (τ i) (.inl hi)),
    mul_zero]

/-- A feasible deleted-bond minor is a product of the local determinants
with factorial weights for the identical rows in each block. -/
theorem determinantMoment_deletedBond_factor
    (A : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hA : ∀ k, (A k).PosSemidef)
    (block : Fin n → Fin (n + 1)) (e : Fin (n + 1))
    (hz : ∀ k i j, i ∉ ({k, (finRotate (n + 1)).symm k} : Finset (Fin (n + 1))) ∨
      j ∉ ({k, (finRotate (n + 1)).symm k} : Finset (Fin (n + 1))) → A k i j = 0)
    (σ₀ : Equiv.Perm (Fin n)) (hσ₀ : DeletedBondMatching block e σ₀) :
    (determinantMoment (deleteEdgeMoments (A ∘ block) e)).re =
      ∏ k : Fin (n + 1),
        let I := {i : Fin n // block i = k}
        let g (i : I) := e.succAbove (σ₀ i.val)
        ((Fintype.card I).factorial : ℝ) * ((A k).submatrix g g).det.re := by
  let M := deleteEdgeMoments (A ∘ block) e
  let L (i : Fin n) := Finset.univ.filter (fun j ↦ block (σ₀.symm j) = block i)
  let V (i : Fin n) := maskMoment (L i) (M i)
  have hmem (σ : Equiv.Perm (Fin n)) (hσ : DeletedBondMatching block e σ) (i : Fin n) :
      σ i ∈ L i := by
    have h := congrFun (deletedBondMatching_labels_eq block e hσ₀ hσ) (σ i)
    simpa only [L, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.symm_apply_apply] using h
  have hsame (σ τ : Equiv.Perm (Fin n)) : (∏ i, M i (σ i) (τ i)) = ∏ i, V i (σ i) (τ i) := by
    have hwhen (i : Fin n) (h : M i (σ i) (τ i) = 0) :
        (∏ i, M i (σ i) (τ i)) = ∏ i, V i (σ i) (τ i) := by
      have hV : V i (σ i) (τ i) = 0 := by simp [V, maskMoment, h]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h, Finset.prod_eq_zero (Finset.mem_univ i) hV]
    by_cases hσ : DeletedBondMatching block e σ
    · by_cases hτ : DeletedBondMatching block e τ
      · exact Finset.prod_congr rfl fun i _ ↦ by simp [V, maskMoment, hmem σ hσ i, hmem τ hτ i]
      · obtain ⟨i, hi⟩ := not_forall.mp hτ
        exact hwhen i (deletedBond_bad_entry_zero A block e hz i (σ i) (τ i) (.inr hi))
    · obtain ⟨i, hi⟩ := not_forall.mp hσ
      exact hwhen i (deletedBond_bad_entry_zero A block e hz i (σ i) (τ i) (.inl hi))
  have hD : determinantMoment M = determinantMoment V := by
    simp only [determinantMoment, hsame]
  let R (i : Fin n) := (V i).submatrix σ₀ σ₀
  have hR : ∀ i, (R i).PosSemidef := fun i ↦
    (maskMoment_posSemidef (L i) ((hA (block i)).submatrix e.succAbove)).submatrix σ₀
  have hRzero (i j l : Fin n) (h : block j ≠ block i ∨ block l ≠ block i) : R i j l = 0 := by
    rcases h with h | h <;> simp [R, V, maskMoment, L, h]
  change (determinantMoment M).re = _
  rw [hD, ← determinantMoment_permute_cols V σ₀]
  change (determinantMoment R).re = _
  rw [determinantMoment_factor_labels R block hR hRzero]
  apply Finset.prod_congr rfl
  intro k _
  let I := {i : Fin n // block i = k}
  let g (i : I) := e.succAbove (σ₀ i.val)
  have hlocal : labelMinorMoments R block k = fun _ : I ↦ (A k).submatrix g g := by
    funext i
    ext j l
    simp only [labelMinorMoments, R, V, maskMoment, Matrix.submatrix_apply, Matrix.of_apply, L,
      Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply, i.property,
      j.property, l.property, and_self, ite_true, M, deleteEdgeMoments, Function.comp_apply, g]
  rw [hlocal, determinantMoment_const, Complex.mul_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, g]
  rfl

end NHBandPoisson
