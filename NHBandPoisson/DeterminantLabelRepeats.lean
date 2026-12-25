module

public import NHBandPoisson.DeterminantLabelBlocks
public import NHBandPoisson.DeterminantReindex
public import NHBandPoisson.AllocationBijections
public import NHBandPoisson.AlignedMinorExpansion

/-! Factor a mixed determinant across matching labeled row and column
fibers and use the repeated-row formula within each fiber. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [LinearOrder B]

def labelRestrictedRepeatedMoment (row col : I → B) (H : B → Matrix I I ℂ) (i : I) : Matrix I I ℂ :=
  maskMoment (Finset.univ.filter (fun j ↦ col j = row i)) (H (row i))

def labelColumnMinor (col : I → B) (H : B → Matrix I I ℂ) (b : B) :
    Matrix {j : I // col j=b} {j : I // col j=b} ℂ :=
  (H b).submatrix Subtype.val Subtype.val

/-- When the row and column fiber sizes match, the moment factors as the
product of local determinants times the factorials of their sizes. -/
theorem determinantMoment_labelRestrictedRepeated (row col : I → B) (H : B → Matrix I I ℂ)
    (hH : ∀ b, (H b).PosSemidef) :
    (determinantMoment (labelRestrictedRepeatedMoment row col H)).re =
      if ∀ b, Fintype.card {i // row i=b} = Fintype.card {j // col j=b} then
        ∏ b : B, ((Fintype.card {j // col j=b}).factorial : ℝ) * (labelColumnMinor col H b).det.re
      else 0 := by
  classical
  let M := labelRestrictedRepeatedMoment row col H
  by_cases hc : ∀ b, Fintype.card {i // row i=b} = Fintype.card {j // col j=b}
  · rw [ite_eq_left hc]
    let ed := (labelPreservingEquivFibers row col).symm (fun b ↦ Fintype.equivOfCardEq (hc b))
    let e : Equiv.Perm I := ed.val
    have he (j : I) : col (e j)=row j := ed.property j
    let A (i : I) : Matrix I I ℂ := (M i).submatrix e e
    have hP (i : I) : (A i).PosSemidef :=
      (maskMoment_posSemidef _ (hH (row i))).submatrix _
    have hS (i j k : I) (h : row j ≠ row i ∨ row k ≠ row i) : A i j k=0 := by
      change maskMoment _ (H (row i)) (e j) (e k) = 0
      rcases h with h | h <;> simp [maskMoment,he,h]
    change (determinantMoment M).re = _
    rw [← determinantMoment_permute_cols M e,determinantMoment_factor_labels A row hP hS]
    apply Finset.prod_congr rfl
    intro b _
    let eb : {i // row i=b} ≃ {j // col j=b} := e.subtypeEquiv (fun j ↦ by rw [he j])
    have hK : labelMinorMoments A row b = fun _ ↦ (labelColumnMinor col H b).submatrix eb eb := by
      funext i
      ext j k
      have hi : row i.val=b := i.property
      have hj : row j.val=b := j.property
      have hk : row k.val=b := k.property
      change maskMoment _ (H (row i.val)) (e j.val) (e k.val) = H b (e j.val) (e k.val)
      simp [maskMoment,hi,hj,hk,he]
    rw [hK,determinantMoment_const,Matrix.det_submatrix_equiv_self, hc b,Complex.mul_re]
    simp
  · rw [ite_eq_right hc]
    change (determinantMoment M).re = 0

    suffices hm : determinantMoment M=0 by simp [hm]
    unfold determinantMoment
    apply Finset.sum_eq_zero
    intro σ _
    have hs : ¬∀ i, col (σ i)=row i := by
      intro hp
      apply hc
      intro b
      exact Fintype.card_congr (σ.subtypeEquiv (fun j ↦ by rw [hp j]))
    simp only [not_forall] at hs
    obtain ⟨i,hi⟩ := hs
    apply Finset.sum_eq_zero
    intro τ _
    have hz : M i (σ i) (τ i)=0 := by simp [M,labelRestrictedRepeatedMoment,maskMoment,hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,mul_zero]

end NHBandPoisson
