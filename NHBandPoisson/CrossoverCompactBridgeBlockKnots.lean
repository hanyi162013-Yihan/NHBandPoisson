module

public import NHBandPoisson.CrossoverCompactHeatBlockOrder
public import NHBandPoisson.CrossoverCompactBridgeInterpolatedPath

/-! At a block knot the interpolated compact bridge is the ordered
product of all completed blocks. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

def crossoverCompactBlockOffset {m : ℕ} (d : Fin m→ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range b, if h : i<m then d ⟨i,h⟩ else 0

@[simp] theorem crossoverCompactBlockOffset_zero {m : ℕ} (d : Fin m→ℕ) :
    crossoverCompactBlockOffset d 0=0 := by simp [crossoverCompactBlockOffset]

theorem crossoverCompactBlockOffset_succ {m : ℕ} (d : Fin m→ℕ) (i : Fin m) :
    crossoverCompactBlockOffset d (i.val+1)=crossoverCompactBlockOffset d i.val+d i := by
  simp only [crossoverCompactBlockOffset,Finset.sum_range_succ,dite_eq_left i.isLt]

theorem crossoverCompactBlockOffset_monotone {m : ℕ} (d : Fin m→ℕ) :
    Monotone (crossoverCompactBlockOffset d) :=
  fun _ _ h ↦ Finset.sum_le_sum_of_subset (Finset.range_mono h)

@[simp] theorem crossoverCompactBlockOffset_total {m : ℕ} (d : Fin m→ℕ) :
    crossoverCompactBlockOffset d m=∑ i,d i := by
  unfold crossoverCompactBlockOffset
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [i.isLt]

theorem crossoverCompactBlockOffset_le {m : ℕ} (d : Fin m→ℕ) {j : ℕ} (hj : j≤m) :
    crossoverCompactBlockOffset d j≤∑ i,d i := by
  rw [← crossoverCompactBlockOffset_total d]
  exact crossoverCompactBlockOffset_monotone d hj

private theorem finSigmaFinEquiv_crossoverCompactBlockOffset {m : ℕ} (d : Fin m→ℕ)
    (i : Fin m) (j : Fin (d i)) :
    (finSigmaFinEquiv (n:=d) ⟨i,j⟩).val=crossoverCompactBlockOffset d i.val+j.val := by
  rw [finSigmaFinEquiv_apply,crossoverCompactBlockOffset,← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [dite_eq_left (a.isLt.trans i.isLt)]
  rfl

private theorem ginibreGroupIntervalProduct_crossoverCompactHeatBlock
    {G : Type*} [Group G] {m L : ℕ} (d : Fin m→ℕ) (hL : (∑ i,d i)≤L) (x : Fin L→G)
    (i : Fin m) :
    ginibreGroupIntervalProduct x (crossoverCompactBlockOffset d i.val)
      (crossoverCompactBlockOffset d (i.val+1))=
    crossoverCompactHeatBlockProducts d (x ∘ Fin.castLE hL) i := by
  have he : crossoverCompactBlockOffset d (i.val+1)-crossoverCompactBlockOffset d i.val=d i := by
    rw [crossoverCompactBlockOffset_succ,Nat.add_sub_cancel_left]
  have hib : crossoverCompactBlockOffset d (i.val+1)≤L :=
    (crossoverCompactBlockOffset_le d (Nat.succ_le_of_lt i.isLt)).trans hL
  unfold ginibreGroupIntervalProduct crossoverCompactHeatBlockProducts
  rw [dite_eq_left hib,← ginibreOrderedFinProduct_cast he]
  apply congrArg ginibreOrderedFinProduct
  funext j
  apply congrArg x
  apply Fin.ext
  change crossoverCompactBlockOffset d i.val+j.val=
    (finSigmaFinEquiv (n:=d) ⟨i,Fin.cast he j⟩).val
  rw [finSigmaFinEquiv_crossoverCompactBlockOffset,Fin.val_cast]

theorem ginibreGroupIntervalProduct_crossoverCompactBlockPrefix
    {G : Type*} [Group G] {m L : ℕ} (d : Fin m→ℕ) (hL : (∑ i,d i)≤L) (x : Fin L→G)
    (i : Fin (m+1)) :
    ginibreGroupIntervalProduct x 0 (crossoverCompactBlockOffset d i.val)=
      ginibreGroupIntervalProduct (crossoverCompactHeatBlockProducts d (x ∘ Fin.castLE hL))
        0 i.val := by
  induction i using Fin.induction with
  | zero =>
    simp [ginibreGroupIntervalProduct,ginibreOrderedFinProduct]
  | succ i ih =>
    simp only [Fin.val_succ,Fin.val_castSucc] at ih ⊢
    let a := crossoverCompactBlockOffset d i.val
    let b := crossoverCompactBlockOffset d (i.val+1)
    let y := crossoverCompactHeatBlockProducts d (x ∘ Fin.castLE hL)
    have hb : b≤L := (crossoverCompactBlockOffset_le d (Nat.succ_le_of_lt i.isLt)).trans hL
    have hab : a≤b := crossoverCompactBlockOffset_monotone d (Nat.le_succ _)
    have hSingle : ginibreGroupIntervalProduct y i.val (i.val+1)=y i := by
      unfold ginibreGroupIntervalProduct
      rw [dite_eq_left (Nat.succ_le_of_lt i.isLt)]
      have e : i.val+1-i.val=1 := Nat.add_sub_cancel_left _ _
      rw [← ginibreOrderedFinProduct_cast e.symm
        (ginibreIntervalSlice y i.val (i.val+1) (Nat.succ_le_of_lt i.isLt))]
      rw [ginibreOrderedFinProduct_succ,ginibreOrderedFinProduct_zero,mul_one]
      congr 1
    rw [← ginibreGroupIntervalProduct_add_adjacent x (Nat.zero_le a) hab hb,
      ← ginibreGroupIntervalProduct_add_adjacent y (Nat.zero_le i.val) (Nat.le_succ _)
        (Nat.succ_le_of_lt i.isLt),ih,ginibreGroupIntervalProduct_crossoverCompactHeatBlock d hL x i]
    exact congrArg (ginibreGroupIntervalProduct y 0 i.val * ·) hSingle.symm

end NHBandPoisson
