module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fintype.Prod

/-! Consecutive groups of unit windows are separated by gaps of
prescribed integer width. The omitted indices have an exact count. -/

@[expose] public noncomputable section

open Function Metric
open scoped BigOperators

namespace NHBandPoisson

def separatedUnitBlockIndex {m b : ℕ} (g : ℕ) (i : Fin m) (j : Fin b) : ℕ :=
  i.val*(b+g)+j.val

theorem separatedUnitBlockIndex_lt {m b g : ℕ} (i : Fin m) (j : Fin b) :
    separatedUnitBlockIndex g i j < m*(b+g) := by
  have h₁ : i.val*(b+g)+j.val < (i.val+1)*(b+g) := by
    rw [Nat.add_mul,one_mul]
    omega
  exact h₁.trans_le (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt))

private theorem separatedUnitBlockIndex_add_le_of_lt {m b g : ℕ}
    {i i' : Fin m} (h : i.val < i'.val) (j j' : Fin b) :
    separatedUnitBlockIndex g i j+(g+1) ≤ separatedUnitBlockIndex g i' j' := by
  have h₁ : separatedUnitBlockIndex g i j+(g+1) ≤ (i.val+1)*(b+g) := by
    rw [Nat.add_mul,one_mul]
    unfold separatedUnitBlockIndex
    omega
  exact h₁.trans ((Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)).trans (Nat.le_add_right _ _))

theorem dist_separatedUnitBlockIndex_ge {m b : ℕ} (g : ℕ) {i i' : Fin m} (h : i ≠ i')
    (j j' : Fin b) :
    (g:ℝ)+1 ≤ dist (separatedUnitBlockIndex g i j:ℝ) (separatedUnitBlockIndex g i' j':ℝ) := by
  have hne : i.val ≠ i'.val := fun he ↦ h (Fin.ext he)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hZ : (separatedUnitBlockIndex g i j:ℝ)+(g:ℝ)+1 ≤ (separatedUnitBlockIndex g i' j':ℝ) := by
      exact_mod_cast (show separatedUnitBlockIndex g i j+g+1 ≤ separatedUnitBlockIndex g i' j' by
        simpa only [Nat.add_assoc] using separatedUnitBlockIndex_add_le_of_lt (g:=g) hlt j j')
    rw [Real.dist_eq,abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) g])]
    linarith
  · have hZ : (separatedUnitBlockIndex g i' j':ℝ)+(g:ℝ)+1 ≤ (separatedUnitBlockIndex g i j:ℝ) := by
      exact_mod_cast (show separatedUnitBlockIndex g i' j'+g+1 ≤ separatedUnitBlockIndex g i j by
        simpa only [Nat.add_assoc] using separatedUnitBlockIndex_add_le_of_lt (g:=g) hlt j' j)
    rw [Real.dist_eq,abs_of_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) g])]
    linarith

theorem injective_separatedUnitBlockIndex (m b g : ℕ) :
    Injective (fun i : Fin m × Fin b ↦ separatedUnitBlockIndex g i.1 i.2) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  have he : i = i' := by
    by_contra hn
    have hd := dist_separatedUnitBlockIndex_ge g hn j j'
    change separatedUnitBlockIndex g i j = separatedUnitBlockIndex g i' j' at h
    rw [h,dist_self] at hd
    linarith [Nat.cast_nonneg (α:=ℝ) g]
  subst i'
  congr 1
  apply Fin.ext
  exact Nat.add_left_cancel h

def separatedUnitBlockIndices (m b g : ℕ) : Finset ℕ :=
  Finset.univ.image (fun i : Fin m × Fin b ↦ separatedUnitBlockIndex g i.1 i.2)

theorem separatedUnitBlockIndices_subset (m b g : ℕ) :
    separatedUnitBlockIndices m b g ⊆ Finset.range (m*(b+g)) := by
  intro n hn
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
  exact Finset.mem_range.mpr (separatedUnitBlockIndex_lt i.1 i.2)

theorem card_separatedUnitBlockIndices (m b g : ℕ) :
    (separatedUnitBlockIndices m b g).card = m*b := by
  unfold separatedUnitBlockIndices
  rw [Finset.card_image_of_injective _ (injective_separatedUnitBlockIndex m b g),
    Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

theorem card_separatedUnitBlockIndices_compl (m b g : ℕ) :
    (Finset.range (m*(b+g)) \ separatedUnitBlockIndices m b g).card = m*g := by
  rw [Finset.card_sdiff_of_subset (separatedUnitBlockIndices_subset m b g),
    Finset.card_range,card_separatedUnitBlockIndices,Nat.mul_add,Nat.add_sub_cancel_left]

theorem sum_separatedUnitBlockIndices {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m b g : ℕ) :
    ∑ n ∈ separatedUnitBlockIndices m b g, f n =
      ∑ i : Fin m, ∑ j : Fin b, f (separatedUnitBlockIndex g i j) := by
  unfold separatedUnitBlockIndices
  rw [Finset.sum_image (injective_separatedUnitBlockIndex m b g).injOn,
    Fintype.sum_prod_type]

end NHBandPoisson
