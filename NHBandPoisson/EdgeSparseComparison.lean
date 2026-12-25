module

public import NHBandPoisson.CycleAmplitudeComparison

/-! Only the rows at the two endpoints can cost a factor in bond isolation. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A mixed determinant vanishes when a row family is supported in fewer
columns than its number of rows. -/
theorem determinantMoment_eq_zero_of_row_support_card_lt (M : I → Matrix I I ℂ)
    (rows cols : Finset I) (hcard : cols.card < rows.card)
    (hzero : ∀ i ∈ rows, ∀ j ∉ cols, ∀ k, M i j k = 0) :
    determinantMoment M = 0 := by
  unfold determinantMoment
  apply Finset.sum_eq_zero
  intro σ _
  have hfall : ∃ i ∈ rows, σ i ∉ cols := by
    by_contra! hc
    exact (not_le_of_gt hcard) (Finset.card_le_card_of_injOn σ
      (fun i hi ↦ hc i (Finset.mem_coe.mp hi)) σ.injective.injOn)
  obtain ⟨i, hi, hij⟩ := hfall
  apply Finset.sum_eq_zero
  intro τ _
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (hzero i hi (σ i) hij (τ i)), mul_zero]

/-- The sign average leaves a covariance unchanged when the flipped bond
has zero row and column. -/
theorem symmetrizeEdgeMoment_eq_of_edge_zero {n : ℕ} (e : Fin (n + 1))
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (h : ∀ i j, i = e ∨ j = e → M i j = 0) :
    symmetrizeEdgeMoment e M = M := by
  have hconj : edgeFlip e * M * edgeFlip e = M := by
    ext i j
    simp only [edgeFlip, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hi : i = e
    · rw [h i j (Or.inl hi), mul_zero, zero_mul]
    · by_cases hj : j = e
      · rw [h i j (Or.inr hj), mul_zero, zero_mul]
      · simp [edgeSign, hi, hj]
  rw [symmetrizeEdgeMoment, hconj, ← two_smul ℝ M, smul_smul]
  norm_num

/-- A cycle bond belongs to the incoming and outgoing pairs of exactly its
two endpoint blocks. -/
theorem incident_iff_endpoint {n : ℕ} (k e : Fin (n + 1)) :
    e = k ∨ e = (finRotate (n + 1)).symm k ↔ k = e ∨ k = finRotate (n + 1) e := by
  let ρ := finRotate (n + 1)
  have h : e = ρ.symm k ↔ k = ρ e := by
    exact ρ.eq_symm_apply.trans eq_comm
  rw [h, eq_comm (a := e)]

/-- If the symmetrized covariance costs at most `C` on each incident row,
isolating the bond costs at most four such factors. Rows with an
overrepresented block contribute zero to the deleted-bond minor. -/
theorem determinantMoment_deletedEdge_le_sparse_cycle {n : ℕ}
    (A : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hA : ∀ i, (A i).PosSemidef)
    (block : Fin n → Fin (n + 1)) (e : Fin (n + 1)) (C : ℝ) (hC : 1 ≤ C)
    (hz : ∀ i j k, j ∉ ({block i, (finRotate (n + 1)).symm (block i)} : Finset (Fin (n + 1))) ∨
      k ∉ ({block i, (finRotate (n + 1)).symm (block i)} : Finset (Fin (n + 1))) → A i j k = 0)
    (hcomp : ∀ i, e = block i ∨ e = (finRotate (n + 1)).symm (block i) →
      (C • A i - symmetrizeEdgeMoment e (A i)).PosSemidef) :
    (determinantMoment (deleteEdgeMoments A e)).re ≤
      C ^ 4 * (determinantMoment (transformEdgeMoments A (cycleIncidenceMatrix ℂ n))).re := by
  let rows (k : Fin (n + 1)) := Finset.univ.filter (fun i : Fin n ↦ block i = k)
  let Q := (determinantMoment (transformEdgeMoments A (cycleIncidenceMatrix ℂ n))).re
  have hQ : 0 ≤ Q := determinantMoment_nonneg _ fun i ↦
    (hA i).mul_mul_conjTranspose_same (cycleIncidenceMatrix ℂ n)ᵀ
  by_cases hc : ∀ k, (rows k).card ≤ 2
  · let S := Finset.univ.filter (fun i : Fin n ↦ e = block i ∨ e = (finRotate (n + 1)).symm (block i))
    let d (i : Fin n) := if i ∈ S then C else 1
    have hS : S = rows e ∪ rows (finRotate (n + 1) e) := by
      ext i
      simp only [S, rows, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact incident_iff_endpoint (block i) e
    have hSc : S.card ≤ 4 := by
      rw [hS]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hc e) (hc _))
    have hd (i : Fin n) : (d i • A i - symmetrizeEdgeMoment e (A i)).PosSemidef := by
      by_cases hi : i ∈ S
      · change (if i ∈ S then C else 1) • A i - symmetrizeEdgeMoment e (A i) |>.PosSemidef
        rw [ite_eq_left hi]
        exact hcomp i (Finset.mem_filter.mp hi).2
      · have he : e ∉ ({block i, (finRotate (n + 1)).symm (block i)} : Finset (Fin (n + 1))) := by
          simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton] using hi
        have hsym : symmetrizeEdgeMoment e (A i) = A i := by
          apply symmetrizeEdgeMoment_eq_of_edge_zero
          intro j k hk
          rcases hk with h | h
          · exact hz i j k (Or.inl (h.symm ▸ he))
          · exact hz i j k (Or.inr (h.symm ▸ he))
        simp only [d, hi, ite_false, one_smul, hsym, sub_self]
        exact Matrix.PosSemidef.zero
    have hprod : (∏ i, d i) ≤ C ^ 4 := by
      calc
        _ = ∏ _i ∈ S, C := by
          rw [show S = Finset.univ.filter (fun i ↦ i ∈ S) by simp, Finset.prod_filter]
        _ = C ^ S.card := Finset.prod_const _
        _ ≤ _ := pow_le_pow_right₀ hC hSc
    exact (determinantMoment_deletedEdge_le_scaled_cycle A hA e d hd).trans
      (mul_le_mul_of_nonneg_right hprod hQ)
  · push Not at hc
    obtain ⟨k, hk⟩ := hc
    let T : Finset (Fin (n + 1)) := {k, (finRotate (n + 1)).symm k}
    let cols := Finset.univ.filter (fun j : Fin n ↦ e.succAbove j ∈ T)
    have ht : T.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have hcols : cols.card ≤ T.card := Finset.card_le_card_of_injOn e.succAbove
      (fun j hj ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2) e.succAbove_right_injective.injOn
    have hzero : determinantMoment (deleteEdgeMoments A e) = 0 := by
      apply determinantMoment_eq_zero_of_row_support_card_lt _ (rows k) cols (by omega)
      intro i hi j hj l
      have hb : block i = k := (Finset.mem_filter.mp hi).2
      have hj' : e.succAbove j ∉ T := by simpa [cols] using hj
      exact hz i _ _ (Or.inl (hb.symm ▸ hj'))
    rw [hzero, Complex.zero_re]
    exact mul_nonneg (pow_nonneg (by linarith only [hC]) _) hQ

end NHBandPoisson
