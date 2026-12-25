module

public import NHBandPoisson.DeterminantReindex

/-! Factor a mixed determinant after selecting the amplitude rows. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace NHBandPoisson

universe u

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- Each row has moment entries only in its assigned column block. -/
def MomentSupportsAssignment (M : I → Matrix I I ℂ) (rows cols : Finset I) : Prop :=
  ∀ i j k, (¬ (i ∈ rows ↔ j ∈ cols) ∨ ¬ (i ∈ rows ↔ k ∈ cols)) → M i j k = 0

/-- A row assignment with the wrong number of rows has zero determinant moment. -/
theorem determinantMoment_eq_zero_of_assignment_card_ne (M : I → Matrix I I ℂ)
    (rows cols : Finset I) (hM : MomentSupportsAssignment M rows cols) (hcard : rows.card ≠ cols.card) :
    determinantMoment M = 0 := by
  classical
  unfold determinantMoment
  apply Finset.sum_eq_zero
  intro σ _
  have hσ : ¬ ∀ i, i ∈ rows ↔ σ i ∈ cols := by
    intro hp
    have e : {i : I // i ∈ rows} ≃ {i : I // i ∈ cols} := σ.subtypeEquiv hp
    exact hcard (by simpa only [Fintype.card_coe] using Fintype.card_congr e)
  simp only [not_forall] at hσ
  obtain ⟨i, hi⟩ := hσ
  apply Finset.sum_eq_zero
  intro τ _
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (hM i (σ i) (τ i) (.inl hi)), mul_zero]

/-- With the correct row count, arbitrary relabellings of each selected
column block give the same factorization into two mixed determinants. -/
theorem determinantMoment_assigned_subtypes (M : I → Matrix I I ℂ)
    (rows cols : Finset I) (hM : MomentSupportsAssignment M rows cols)
    (hpos : ∀ i, (M i).PosSemidef)
    (f : {i : I // i ∈ rows} ≃ {i : I // i ∈ cols})
    (g : {i : I // i ∉ rows} ≃ {i : I // i ∉ cols}) :
    determinantMoment M =
      determinantMoment (fun i : {j : I // j ∈ rows} ↦ (M i.val).submatrix
        (fun j ↦ (f j).val) (fun j ↦ (f j).val)) *
      determinantMoment (fun i : {j : I // j ∉ rows} ↦ (M i.val).submatrix
        (fun j ↦ (g j).val) (fun j ↦ (g j).val)) := by
  let A (i : {j : I // j ∈ rows}) := (M i.val).submatrix
    (fun j ↦ (f j).val) (fun j ↦ (f j).val)
  let B (i : {j : I // j ∉ rows}) := (M i.val).submatrix
    (fun j ↦ (g j).val) (fun j ↦ (g j).val)
  let er := Equiv.sumCompl (fun i : I ↦ i ∈ rows)
  let ec := (Equiv.sumCongr f g).trans (Equiv.sumCompl (fun i : I ↦ i ∈ cols))
  have he : (fun j ↦ (M (er j)).submatrix ec ec) = assignedBlockMoments A B := by
    have hf (j : {i : I // i ∈ rows}) : (f j).val ∈ cols := (f j).property
    have hg (j : {i : I // i ∉ rows}) : (g j).val ∉ cols := (g j).property
    funext i
    ext j k
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k
    · rfl
    · change M i.val (f j).val (g k).val = 0
      exact hM _ _ _ (.inr (fun h ↦ hg k (h.mp i.property)))
    · change M i.val (g j).val (f k).val = 0
      exact hM _ _ _ (.inl (fun h ↦ hg j (h.mp i.property)))
    · change M i.val (g j).val (g k).val = 0
      exact hM _ _ _ (.inl (fun h ↦ hg j (h.mp i.property)))
    · change M i.val (f j).val (f k).val = 0
      exact hM _ _ _ (.inl (fun h ↦ i.property (h.mpr (hf j))))
    · change M i.val (f j).val (g k).val = 0
      exact hM _ _ _ (.inl (fun h ↦ i.property (h.mpr (hf j))))
    · change M i.val (g j).val (f k).val = 0
      exact hM _ _ _ (.inr (fun h ↦ i.property (h.mpr (hf k))))
    · rfl
  have hA (i : {j : I // j ∈ rows}) : (A i).PosSemidef := (hpos i.val).submatrix _
  have hB (i : {j : I // j ∉ rows}) : (B i).PosSemidef := (hpos i.val).submatrix _
  change determinantMoment M = determinantMoment A * determinantMoment B
  rw [← determinantMoment_separate_reindex M er ec, he, determinantMoment_assignedBlockMoments A B hA hB]

end NHBandPoisson
