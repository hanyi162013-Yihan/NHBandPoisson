module

public import NHBandPoisson.DeterminantAssignments

/-! Sum over all choices of rows that fill the amplitude columns. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A bijection between equal-cardinality row and column selections. -/
noncomputable def assignmentEquiv (rows cols : Finset I) (h : rows.card = cols.card) :
    {i : I // i ∈ rows} ≃ {i : I // i ∈ cols} :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using h)

/-- The corresponding bijection between the complementary selections. -/
noncomputable def assignmentComplEquiv (rows cols : Finset I) (h : rows.card = cols.card) :
    {i : I // i ∉ rows} ≃ {i : I // i ∉ cols} := by
  let C (s : Finset I) : {i : I // i ∉ s} ≃ {i : I // i ∈ sᶜ} :=
    Equiv.subtypeEquivRight (fun _ ↦ Finset.mem_compl.symm)
  have h' : (rowsᶜ).card = (colsᶜ).card := by rw [Finset.card_compl, Finset.card_compl, h]
  exact (C rows).trans ((assignmentEquiv rowsᶜ colsᶜ h').trans (C cols).symm)

/-- For a fixed assignment, record the two moments on its selected minor
and complementary minor. -/
noncomputable def assignedMinorProduct (A B : I → Matrix I I ℂ)
    (rows cols : Finset I) (h : rows.card = cols.card) : ℂ :=
  let f := assignmentEquiv rows cols h
  let g := assignmentComplEquiv rows cols h
  determinantMoment (fun i : {j : I // j ∈ rows} ↦ (A i.val).submatrix
      (fun j ↦ (f j).val) (fun j ↦ (f j).val)) *
    determinantMoment (fun i : {j : I // j ∉ rows} ↦ (B i.val).submatrix
      (fun j ↦ (g j).val) (fun j ↦ (g j).val))

/-- Independent groups of columns split the squared determinant moment
into a sum of products of nonnegative minor moments over row assignments. -/
theorem determinantMoment_split_columns (A B : I → Matrix I I ℂ) (cols : Finset I)
    (hA : ∀ i j k, j ∉ cols ∨ k ∉ cols → A i j k = 0)
    (hB : ∀ i j k, j ∈ cols ∨ k ∈ cols → B i j k = 0)
    (hAp : ∀ i, (A i).PosSemidef) (hBp : ∀ i, (B i).PosSemidef) :
    determinantMoment (fun i ↦ A i + B i) =
      ∑ rows : Finset I, if h : rows.card = cols.card then assignedMinorProduct A B rows cols h else 0 := by
  rw [show (fun i ↦ A i + B i) = (fun i ↦ B i + A i) from funext (fun i ↦ add_comm _ _),
    determinantMoment_add_rows]
  apply Finset.sum_congr rfl
  intro rows _
  let M (i : I) := if i ∈ rows then A i else B i
  have hM : MomentSupportsAssignment M rows cols := by
    intro i j k hi
    by_cases hir : i ∈ rows
    · rw [show M i = A i from ite_eq_left hir]
      apply hA
      rcases hi with hj | hk
      · exact .inl (fun h ↦ hj (iff_of_true hir h))
      · exact .inr (fun h ↦ hk (iff_of_true hir h))
    · rw [show M i = B i from ite_eq_right hir]
      apply hB
      rcases hi with hj | hk
      · exact .inl (by_contradiction (fun h ↦ hj (iff_of_false hir h)))
      · exact .inr (by_contradiction (fun h ↦ hk (iff_of_false hir h)))
  have hp (i : I) : (M i).PosSemidef := by
    by_cases hi : i ∈ rows <;> simp [M, hi, hAp, hBp]
  by_cases hc : rows.card = cols.card
  · rw [dite_eq_left hc]
    let f := assignmentEquiv rows cols hc
    let g := assignmentComplEquiv rows cols hc
    have h := determinantMoment_assigned_subtypes M rows cols hM hp f g
    have h1 : (fun i : {j : I // j ∈ rows} ↦ (M i.val).submatrix (fun j ↦ (f j).val) (fun j ↦ (f j).val)) =
        fun i : {j : I // j ∈ rows} ↦ (A i.val).submatrix (fun j ↦ (f j).val) (fun j ↦ (f j).val) := by
      funext i
      rw [show M i.val = A i.val from ite_eq_left i.property]
    have h2 : (fun i : {j : I // j ∉ rows} ↦ (M i.val).submatrix (fun j ↦ (g j).val) (fun j ↦ (g j).val)) =
        fun i : {j : I // j ∉ rows} ↦ (B i.val).submatrix (fun j ↦ (g j).val) (fun j ↦ (g j).val) := by
      funext i
      rw [show M i.val = B i.val from ite_eq_right i.property]
    rw [h1, h2] at h
    exact h
  · rw [dite_eq_right hc]
    exact determinantMoment_eq_zero_of_assignment_card_ne M rows cols hM hc

end NHBandPoisson
